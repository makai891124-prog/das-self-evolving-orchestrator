"""Explore empirical counterexamples, literal variations and ablations of generated logic."""

from .craft import *
from ..frames.bench import prefix, plan, roll, solve, choices, scalar
from copy import deepcopy


@lru_cache(None)
def programs():
    raw = {**read(HOME / "coordinates.json"), **read(HOME / "mutations.json")}
    pool = {}
    for k, v in read(HOME / "exploration.json").items():
        if "error" in v or not v["distinct"]:
            continue
        fn = decode(raw[k]["text"], k[:-1])
        if ast.dump(fn) not in pool:
            pool[ast.dump(fn)] = (k, fn)
    return dict(pool.values())


@lru_cache(None)
def predicates():
    terms = {}
    repaired = read(HOME / "mutations.json")
    for k, r in read(HOME / "repairs.json").items():
        if r["role"] != "finish" or "error" in r["result"]:
            continue
        fn = decode(repaired[k]["text"], "finish")
        # Enumerate conjunction deletions without naming required fields.
        for v in ast.walk(fn):
            if isinstance(v, ast.Compare):
                text = ast.unparse(v)
                probe = deepcopy(fn)
                probe.body = [ast.Return(v)]
                terms[text] = probe
    return terms


def mask(event):
    return sum(1 << i for i, fn in enumerate(predicates().values()) if test(fn, event))


def compressed(rows):
    return [(z["sign"], [(mask(e), e[-1]) for e in z["events"]]) for z in rows]


def reviews(z):
    return {k: decide(fn, z) for k, (role, fn) in first().items() if role == "review"}


def verdict(data, bits):
    stops = wrong = saved = 0
    for sign, events in data:
        for m, left in events:
            if m & bits == bits:
                stops += 1
                wrong += bool(sign)
                saved += left
                break
    stats = [len(data), stops, wrong, saved]
    return dict(stats=stats, votes=reviews(stats))


def fit(rows):
    data = compressed(rows)
    entries = {}
    for i in range(1, 1 << len(predicates())):
        q = verdict(data, i)
        q["tests"] = [t for j, t in enumerate(predicates()) if (i >> j) & 1]
        entries[i] = q

    def quality(i):
        q = entries[i]
        return sum(q["votes"].values()), q["stats"][3], -len(q["tests"])

    top = max(entries, key=quality)
    return dict(selected=top, result=entries[top], n=len(entries), all=entries)


def pool(old):
    # Lift integer literals in the model's expression to all valid source positions.
    model = next(f for k, (role, f) in first().items() if role == "scores")
    expr = model.body[0].value
    if (
        not isinstance(expr, ast.Tuple)
        or len(expr.elts) != 2
        or not all(isinstance(n, ast.Constant) for n in expr.elts)
    ):
        raise ValueError("shape")
    return tuple(n.value for n in expr.elts), list(combinations(range(old), 2))


def panel(f, r, prior, a):
    pay = [-y for y, x in a["obs"]] + [prior[1]]
    base = max(pay[:14])
    runs = {}
    for s in set(pay):
        # At a tie the newer point wins. Below that ceiling all inherited scores are overwritten.
        key = max(base, s)
        if key not in runs:
            runs[key] = rollout(f, r, [prior[0], s])
    return [runs[max(base, s)] for s in pay]


def explore(cache):
    original, pairs = pool(19)
    data = list(exercises(cache))
    f = policies()[0]
    totals = {p: Counter() for p in pairs}
    # Compute every candidate pair on actual logged observations.
    for tag, c, r, prior, a in data:
        runs = panel(f, r, prior, a)
        for p in pairs:
            s, t = p
            z = pair(runs[s], runs[t], "literal")
            totals[p].update(fork=int(z["first"] < 4), change=int(bool(z["sign"])))
            if z["sign"]:
                for k, (role, fn) in first().items():
                    if role == "stop":
                        totals[p][k] += int(any(test(fn, e) for e in z["events"]))

    def rank(p):
        v = totals[p]
        return (
            sum(n for k, n in v.items() if k.startswith("stop")),
            v["change"],
            v["fork"],
        )

    pick = max(totals, key=rank)
    return dict(
        initial=original,
        prior=totals[original],
        chosen=pick,
        best=totals[pick],
        count=len(pairs),
        distinct=len(set(rank(p) for p in pairs)),
    )


def play31(f, r, prior, a, fn=None):
    # Same original quantization and writer. Change one actual query only.
    task = r[3]
    paid = start(task, r[4], r[5])[0]
    state = prior if a == 1 else []
    for t in range(18):
        loss, x = paid[t]
        state, q, _ = step(f, rankvec(x), scalar(loss), t, state)
        if 13 <= t < 17:
            if t == 13 and a == 2:
                q = [v / 200 for v in prior[0]]
            if t == 13 and fn is not None:
                q = [v / 200 for v in vector(fn, rankvec(q))]
            paid.append(task.buy(q))
    return task.finish(paid)


def policy(cache):
    f = policies()[0]
    evidence = defaultdict(lambda: [Counter(), Counter()])
    for tag in TAGS:
        for name, h, series in series32(tag, False, cache):
            prior = play(f, h, None, 0, False)[0]
            for c, g in enumerate(series):
                r = g[0]
                a = plan(prefix(r, prior))["v31"]
                ref = roll(f, r, prior, ["", a, a])["loss"]
                if play31(f, r, prior, a) != ref:
                    raise ValueError("original")
                for k, fn in programs().items():
                    sign = diff(play31(f, r, prior, a, fn), ref)
                    evidence[k][c][sign] += 1

    def rank(k):
        gains = [p[1] - p[-1] for p in evidence[k]]
        return min(gains), sum(gains)

    return dict(
        selected=max(evidence, key=rank),
        observations={k: [[q[1], q[-1], q[0]] for q in t] for k, t in evidence.items()},
    )


def train(cache):
    data = read(cache / "events_a.json")
    literal = explore(cache)
    first_fit = fit(data)
    print("old", literal, first_fit["result"], flush=True)
    f = policies()[0]
    newer = defaultdict(list)
    for tag, c, r, p, a in exercises(cache):
        branches = panel(f, r, p, a)
        i, j = literal["chosen"]
        newer["induced"].append(pair(branches[i], branches[j], "induced"))
        for k, fn in programs().items():
            z = vector(fn, rankvec(a["queries"][0]))
            newer[k].append(pair(a, rollout(f, r, p, (0, z)), k))
    reports = {}
    for k, rows in newer.items():
        reports[k] = verdict(compressed(rows), first_fit["selected"])
        data.extend(rows)
    second = fit(data)
    older = read(cache / "events_b.json")
    review = verdict(compressed(older), second["selected"])
    third = fit(data + older)
    rule = policy(cache)
    print("revised", second["result"], review, third["result"], rule, flush=True)
    put(
        HOME / "induced.json",
        dict(
            literal=literal,
            initial=first_fit,
            challenge=reports,
            revised=second,
            b=review,
            frozen=third,
            policy=rule,
        ),
    )


if __name__ == "__main__":
    train(Path(sys.argv[1]))
