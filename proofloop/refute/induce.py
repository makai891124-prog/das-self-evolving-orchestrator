"""A bounded search over comparisons and reductions harvested from the actual submissions."""

import ast
from copy import deepcopy
from .pressure import *


def collect():
    pool = {}
    for k, v in {
        **read(HOME / "programs.json"),
        **read(HOME / "rewrites.json"),
    }.items():
        role = k.rstrip("0123456789").removeprefix("r")
        try:
            src = ast.unparse(decode(v["text"], role))
        except Exception:
            continue
        pool.setdefault(src, role)
    return pool


def proposals(pool):
    signs = sorted(set(z for r in corpus() for z in r))
    for src, role in pool.items():
        if role != "show":
            continue
        yield src
        node = decode(src, role)
        for j, b in enumerate(ast.walk(node)):
            if not isinstance(b, ast.Compare) or len(b.ops) != 1:
                continue
            for op, token in product([ast.Gt, ast.Lt, ast.NotEq, ast.Eq], signs):
                new = deepcopy(node)
                el = list(ast.walk(new))[j]
                el.ops = [op()]
                el.comparators = [ast.Constant(token)]
                yield ast.unparse(new)


def maskset(pool, bank):
    options = {}
    for txt in dict.fromkeys(proposals(pool)):
        try:
            fn = decode(txt, "show")
            pairs = [attempt(fn, e, "show") for e in bank]
        except Exception:
            continue
        sig = tuple(s for s, empty in pairs)
        gain = sum(n for (e, n), s in zip(bank.items(), sig) if sum(s) > 0 >= sum(e))
        empty = sum(n for n, p in zip(bank.values(), pairs) if p[1])
        if sig not in options or options[sig][1] > empty:
            options[sig] = [gain, empty, txt]
    return sorted(options.values(), key=lambda v: (-v[0], v[1], len(v[2]), v[2]))


def trials(masks, bank):
    data = Counter()
    for e, n in bank.items():
        for _, _, src in masks:
            s = attempt(decode(src, "show"), e, "show")[0]
            data[e, s] += n
    return data


def atoms38(pool):
    # Merge the model's own unary reductions, data variables and comparison points.
    reductions = set()
    limits = set(z for r in corpus() for z in r)
    for s, k in pool.items():
        for t in ast.walk(decode(s, k)):
            if (
                isinstance(t, ast.Call)
                and isinstance(t.func, ast.Name)
                and t.func.id in ("min", "max", "sum", "len", "any", "all")
                and len(t.args) == 1
            ):
                reductions.add(t.func.id)
            if isinstance(t, ast.Constant) and type(t.value) == int:
                limits.add(t.value)
    for name, variable, op, t in product(
        sorted(reductions), "ES", (">", "==", "<"), sorted(limits)
    ):
        yield f"{name}({variable}) {op} {t}"


def rules(pool, data):
    labels = [sum(s) > 0 >= sum(e) for e, s in data]
    weights = list(data.values())
    pred = {}
    for q in atoms38(pool):
        fn = decode("def object(E,S): return " + q, "object")
        try:
            sig = tuple(flag(fn, e, s) for e, s in data)
        except Exception:
            continue
        if any(sig) and not all(sig):
            pred.setdefault(sig, q)

    def mismatch(v):
        return sum(w for i, w in enumerate(weights) if labels[i] != v[i])

    def learn(ids, d):
        w = sum(weights[i] for i in ids)
        pos = sum(weights[i] for i in ids if labels[i])
        answer = (min(pos, w - pos), 0, str(2 * pos > w))
        if d == 0 or not answer[0]:
            return answer
        for sig, q in pred.items():
            l = tuple(i for i in ids if sig[i])
            r = tuple(i for i in ids if not sig[i])
            if not l or not r:
                continue
            a, b = learn(l, d - 1), learn(r, d - 1)
            prop = (a[0] + b[0], 1 + a[1] + b[1], f"({a[2]} if {q} else {b[2]})")
            if prop < answer:
                answer = prop
        return answer

    archive = []
    for src, role in pool.items():
        if role != "object":
            continue
        try:
            err = mismatch([flag(decode(src, role), e, s) for e, s in data])
        except Exception:
            continue
        archive.append([err, src])
    depth = [learn(tuple(range(len(labels))), j) for j in range(3)]
    return dict(
        original=sorted(archive),
        splits=depth,
        program="def object(E,S): return " + depth[-1][2],
        pairs=len(data),
        total=sum(weights),
        tests=len(pred),
    )


def choose():
    pool = collect()
    bank = corpus()
    masks = maskset(pool, bank)
    judge = rules(pool, trials(masks, bank))
    print("masks", len(masks), masks[0], "depth", judge["splits"], flush=True)
    tweaks = []
    for src, role in pool.items():
        if role == "vary":
            try:
                a = [checked(decode(src, role), e, role) for e in bank]
            except Exception:
                continue
            tweaks.append(
                (
                    len(set(a)),
                    sum(
                        n
                        for (e, n), v in zip(bank.items(), a)
                        if (sum(e) > 0) != (sum(v) > 0)
                    ),
                    src,
                )
            )
    feature = next(s for s, k in pool.items() if k == "feature")
    return dict(
        judge=judge,
        masks=masks,
        feature=feature,
        changes=sorted(tweaks, reverse=True),
        writer_count=len(pool),
    )


if __name__ == "__main__":
    put(HOME / "chosen.json", choose())
