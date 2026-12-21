"""A model-derived projection, checked on the entire coordinate alphabet."""

from .repair import *
from ..rejoin import learn as training
from time import perf_counter_ns


@lru_cache(None)
def actions():
    attacks = {
        k: decode(v["text"], "change")
        for k, v in read(ROOT / "revisions.json").items()
        if k.startswith("attack") and isinstance(read(ROOT / "feedback.json")[k], dict)
    }
    return {"stay": None, **models("change"), **attacks, **v34.programs()}


def perturb(name, q, left):
    if name == "stay":
        return q
    fn = actions()[name]
    if fn.name == "change":
        return change(fn, q, left)
    return [v / 200 for v in v34.vector(fn, rankvec(q))]


def unary(expr):
    if type(expr) != ast.ListComp or len(expr.generators) != 1:
        return
    g = expr.generators[0]
    if (
        g.ifs
        or g.is_async
        or not isinstance(g.target, ast.Name)
        or ast.unparse(g.iter) != "x"
    ):
        return
    if g.target.id == "x" or any(
        isinstance(t, ast.Name) and t.id not in (g.target.id, "int")
        for t in ast.walk(expr.elt)
    ):
        return
    return g.target.id


def factor(src):
    # Inspect the pinned host adapter, never execute generated source.
    body = ast.parse(src).body[0].body
    for i, stmt in enumerate(body):
        if (
            not isinstance(stmt, ast.Assign)
            or not unary(stmt.value)
            or len(stmt.targets) != 1
            or not isinstance(stmt.targets[0], ast.Name)
        ):
            continue
        # Every use of the query must pass through this one assignment.
        if any(
            isinstance(n, ast.Name) and n.id == "x"
            for s in body
            if s is not stmt
            for n in ast.walk(s)
        ):
            continue
        e = stmt.value.elt
        if (
            isinstance(e, ast.Call)
            and ast.unparse(e.func) == "int"
            and len(e.args) == 1
            and not e.keywords
        ):
            e = e.args[0]
        cond = e.test if isinstance(e, ast.IfExp) else e
        if ast.unparse(cond) != unary(stmt.value) + " >= 0":
            continue
        if e != cond and not all(
            isinstance(ast.literal_eval(x), int) for x in (e.body, e.orelse)
        ):
            continue
        return ast.unparse(stmt)


def certify(fn, src):
    if (
        not factor(src)
        or len(fn.body) != 1
        or not isinstance(fn.body[0], ast.Return)
        or not unary(fn.body[0].value)
    ):
        return
    seen = {}
    for i in range(-1000, 1001):
        (k,) = key(fn, [i])
        if seen.setdefault(k, i >= 0) != (i >= 0):
            return
    # Equality implies identical observable vector. Compile by tabulation.
    return {i: key(fn, [i])[0] for i in range(-1000, 1001)}


@lru_cache(None)
def table(k, src):
    if not k:
        return None
    fn = decode(read(ROOT / "revisions.json")[k]["text"], "key")
    m = certify(fn, src)
    if not m:
        raise ValueError("no certificate")
    return m


def transfer(cache):
    log = {}
    for tag in TAGS:
        src, rows = trainset(tag, cache)
        entries = {}
        for k, v in read(ROOT / "feedback.json").items():
            if k.startswith("attack") or type(v) != list:
                continue
            fn = decode(read(ROOT / "revisions.json")[k]["text"], "key")
            try:
                n, bad = assess(fn, rows)
                valid = bool(certify(fn, src))
            except Exception:
                continue
            entries[k] = [n, bad, valid]
        eligible = [k for k, (n, b, c) in entries.items() if n and not b and c]
        best = max(eligible, key=lambda k: entries[k][0], default=None)
        log[tag] = dict(tests=entries, selected=best, factor=factor(src))
    return log


def proposals(x, pos, names):
    return {k: perturb(k, x.proposal, 3 - pos) for k in names}


def run_menu(f, r, pos, x, y, qs, names, mode, project=None, stop=False):
    # Reset memo on every pair. Both histories share one objective instance.
    task = r[3]
    book = {}
    outcomes = [[], []]
    calls = 0
    direct = mode == "raw"
    task.reset()
    for k in names:
        for side, s in enumerate((x, y)):
            m = [s.point, s.ceiling]
            best = s.paid
            q = qs[side][k]
            for t in range(pos + 1, 4):
                if not direct:
                    idx = tuple(q)
                    if mode == "model" and project:
                        idx = tuple(map(project.__getitem__, rankvec(q)))
                    elif mode == "adapter":
                        if r[0] in ("bits", "cuts"):
                            idx = tuple(v >= 0 for v in q)
                        elif r[0] == "routes":
                            idx = tuple(sorted(range(len(q)), key=q.__getitem__))
                if direct or idx not in book:
                    cost, z = task.buy(q)
                    calls += 1
                    if not direct:
                        book[idx] = (cost, None if z is q else z)
                else:
                    cost, z = book[idx]
                    if z is None:
                        z = q
                best = max(best, -cost)
                if t < 3:
                    m, q = advance(f, t + 14, m, -cost, z)
            outcomes[side].append(best)
        if stop and outcomes[0][-1] != outcomes[1][-1]:
            break
    return outcomes, calls


def witness(f, r, pos, x, y, proj):
    names = list(actions())
    qs = [proposals(s, pos, names) for s in (x, y)]
    seq, bill = run_menu(f, r, pos, x, y, qs, names, "raw")
    # All transformed proposals and writer outputs are on the same grid.
    if any(a != [v / 200 for v in rankvec(a)] for row in qs for a in row.values()):
        raise ValueError("grid")
    return dict(f=f, r=r, pos=pos, x=x, y=y, qs=qs, proj=proj, seq=seq, bill=bill)


def charges(w, names, mode="memo", stop=True):
    ans, n = run_menu(
        w["f"], w["r"], w["pos"], w["x"], w["y"], w["qs"], names, mode, w["proj"], stop
    )
    return ans[0] == ans[1], n, ans


def tested(w, names, mode="memo", stop=True):
    eq, n, ans = charges(w, names, mode, stop)
    a, b = w["seq"]
    for p, seq in zip(ans, (a, b)):
        if p != [seq[list(actions()).index(k)] for k in names[: len(p)]]:
            raise ValueError("cache drift")
    return eq, n


def oldcases(tag, cache, batch, off, chosen):
    yield from stream(tag, cache, batch, off, chosen, v34.fresh)


def stream(tag, cache, batch, off, chosen, source):
    f = policies()[0]
    for name, u, h, groups, _ in source(tag, batch, off, cache):
        p = play(f, h, None, 0, True)[0]
        proj = table(chosen, adapter(h[3]))
        for j, k, r, a, b, pin in boundaries(f, p, groups[0], groups[1][1]):
            if s := next(cases(a, b), None):
                w = witness(f, r, *s, proj)
                if [v[0] for v in w["seq"]] != [z["states"][-1].paid for z in (a, b)]:
                    raise ValueError("replay")
                yield [name, u, j, k], w


def apply(f, r, p, a, name):
    fn = actions()[name]
    if fn is None or fn.name != "change":
        return v34.play31(f, r, p, a, fn)

    def substitute(fn, q):
        return rankvec(change(fn, [v / 200 for v in q], 3))

    with override.object(training, "vector", substitute):
        return v34.play31(f, r, p, a, fn)
