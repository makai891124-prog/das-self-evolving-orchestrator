"""Counterexample repair and second prospective protocol. The original never switches."""

from .learn import *

LATER = {
    "industry": (
        "Ecdat",
        25591002,
        dict(Bids=126, Capm=516, Clothing=400, Doctor=485, Gasoline=342, Labour=569),
    ),
    "environment": (
        "DAAG",
        25591987,
        dict(
            ais=202, antigua=288, bomsoi=106, greatLakes=92, leafshape=286, tinting=182
        ),
    ),
}


def extra():
    prior = {v for g in panels() for p in g for v in p}
    prior.update(tuple(v[:10]) for v in OLD["withheld"][0])
    prior.update(v[:10] for v in history()[1])
    return [sample_pairs(s, 256, prior) for s in (25019788, 25019789)]


def project(src):
    universe = list(product((-1, 0, 1), repeat=8))

    def raw(x):
        return (apply(src, x), apply(src, tuple(-i for i in x)))

    both = list(map(raw, universe))
    first = next((x for x, (p, q) in zip(universe, both) if p != -q), None)
    pool = []
    for a, b in product((-1, 0, 1), repeat=2):
        vals = [a * p + b * q for p, q in both]
        if not any(vals) or any(x != -y for x, y in zip(vals, reversed(vals))):
            continue
        pool.append((a, b))
    return first, max(pool) if pool else None


def coded(src, t, coef):
    return coef[0] * apply(src, t) + coef[1] * apply(src, tuple(-i for i in t))


def repair(cache):
    book = read(HERE / "generation.json")
    groups = panels()[:3]
    banks = [routes(restore(tag, cache)) for tag in TESTS]
    schema = read(HOME / "policy.json")["schema"]
    cases = {}
    for off in [False, True]:
        Z = traces(sum(groups, []), experiment(off), list(map(getter, schema)))
        Y = [
            sum(r[5] for r in g)
            for P, B in zip(groups, banks)
            for g in outcomes(P, B, False, 23, off)
        ]
        pool = []
        rules = []
        for src in dict.fromkeys(
            v["text"]
            for k, v in book.items()
            if k.startswith("isolated" if off else "full")
        ):
            failure, coef = project(src)
            rules.append(dict(src=src, first=failure, coef=coef))
            if coef:
                for j in range(len(schema)):
                    D = [coded(src, x, coef) for x in signals(Z, j)]
                    pool.append(
                        dict(
                            src=src,
                            coef=coef,
                            channel=j,
                            valid=assess_(D, Y, len(groups[0])),
                            table=fit_(D, Y),
                        )
                    )
        winner = choose(pool)
        baseline = read(HERE / "policy.json")[str(off)]["base"]
        selected = choose([baseline, winner])
        if min(z["net"] for z in selected["valid"]) <= 0:
            selected = None
        print(
            off,
            rules[0]["first"],
            winner["channel"],
            [r["net"] for r in winner["valid"]],
            selected == winner,
        )
        cases[str(off)] = dict(rules=rules, winner=winner, selected=selected)
    put(HERE / "repair.json", cases)


def seal2():
    if seal() != read(HOME / "lock.json"):
        raise ValueError("first experiment drift")
    paths = (
        list(HERE.glob("*.py"))
        + [HERE / (k + ".json") for k in ("generation", "policy", "repair")]
        + [HOME / "lock.json"]
    )
    return {
        p.relative_to(HERE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in paths
    }


def recommend(P, off):
    doc = read(HERE / "repair.json")[str(off)]
    seq = experiment(off)
    schema = read(HOME / "policy.json")["schema"]
    Z = traces(P, seq, list(map(getter, schema)))
    out = {"original": [0] * len(P), "all": [1] * len(P)}
    for name, r in [
        ("trace", read(HERE / "policy.json")[str(off)]["base"]),
        ("repaired", doc["winner"]),
        ("selected", doc["selected"]),
    ]:
        if not r:
            out[name] = out["original"]
            continue
        feat = signals(Z, r["channel"])
        D = [coded(r["src"], x, r.get("coef", (1, 0))) for x in feat]
        out[name] = actions(D, r["table"])
        # Bind the selected path once. Demand exact equivalence to full instrumentation.
        fast = traces(P, seq, [getter(schema[r["channel"]])])
        if signals(fast, 0) != feat:
            raise ValueError("drift")
    out["direct"] = [sign(truth(p, seq)[5]) for p in P]
    return out


def deployment(P, B, cap, j, off, A):
    vals = outcomes(P, B, cap, j, off)
    Y = [sum(r[5] for r in g) for g in vals]
    result = {}
    for name, votes in A.items():
        h = payoff(votes, Y)
        h["path_wins"] = sum(z[5] > 0 for v, g in zip(votes, vals) if v > 0 for z in g)
        h["path_harm"] = sum(z[5] < 0 for v, g in zip(votes, vals) if v > 0 for z in g)
        h["by_actor"] = [
            payoff(
                [v for v, (a, b) in zip(votes, P) if (a[8] == b[8]) == same],
                [y for y, (a, b) in zip(Y, P) if (a[8] == b[8]) == same],
            )
            for same in [True, False]
        ]
        result[name] = h
    if off and j == 14 and any(Y):
        raise ValueError("alias")
    return result


def run_panel(tag, cache):
    if read(HERE / "lock.json") != seal2():
        raise ValueError("changed")
    path = HERE / (tag + ".json")
    known = read(path) if path.exists() else {}
    P = extra()[list(LATER).index(tag)]
    A = [recommend(P, off) for off in (False, True)]
    with patch.dict(PANELS, LATER):
        groups, clock, info = acquire(tag, cache, known)
    B = routes(groups)
    report = {}
    for cap, j, off in CONTEXT:
        r = deployment(P, B, cap, j, off, A[int(off)])
        report[str((cap, j, off))] = r
        print(tag, cap, j, off, {k: v["net"] for k, v in r.items()}, flush=True)
    put(
        path,
        dict(
            sources=info,
            telemetry=clock,
            performance=report,
            actions=A,
            jobs=accounting(groups),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "repair":
        repair(Path(sys.argv[2]))
    elif sys.argv[1] == "seal":
        put(HERE / "lock.json", seal2())
    else:
        run_panel(sys.argv[1], Path(sys.argv[2]))
