"""Generate a stronger counterexample by deleting inputs from previously selected
programs. Only use the first, reopened suite to fit the next competitor."""

from .contest.blind import *


HERE = BASE.parent / "order_study"


def minor_pool(plan):
    # Deletion includes the rank-zero constant expression and identification
    # of all rank labels in a term. No list of preferred competing formulas.
    pool = set()
    ranks = {j for terms in plan for j, k in terms}
    for terms in plan:
        for n in range(len(terms) + 1):
            for z in combinations(map(tuple, terms), n):
                pool.add(z)
                total = sum(k for j, k in z)
                if total:
                    pool.update(((j, total),) for j in ranks)
    return sorted(pool)


def fit_ablations():
    pool = minor_pool(VAR["chosen"])
    result = {}
    for off in (False, True):
        old = read(BASE / "bbob.json")["result"][str(off)]["overall"]
        cost = {v: [] for v in pool}
        n = 0
        # Both presentations are charged in exactly the same way as in the first test.
        for i, d, s in product(range(1, 25), (2, 10, 40), range(16, 26)):
            task = Black(i, d, s)
            design = choices(d, 2700000 + i * 10000 + (d + 1) * 100 + s, off)
            f = task.problem
            for r in (False, True):
                _, sig, c, rows = readout(f, design, r)
                if (
                    key(features(c, *[[0, y] for y in sig]), OLD[True]["axes"])
                    != DIAG["label"]
                ):
                    continue
                X = [v for z, v in rows]
                for v in pool:
                    y = f(point(v, X))
                    cost[v].append(
                        round(log1p(max(0.0, min(y, rows[0][0]) - f.optimum.y)) * 1e6)
                    )
                n += 1
        if n != old["trigger"]:
            raise ValueError("gate drift")
        simpler = [v for v in pool if len(v) <= 1]
        p = choose({k: cost[k] for k in simpler}, range(n), len(VAR["chosen"]))
        q = choose(cost, range(n), len(VAR["chosen"]))
        result[str(off)] = dict(
            n=n,
            size=len(pool),
            additional_evaluations=sum(len(v) for v in cost.values()),
            simple=p,
            full=q,
        )
        print(off, result[str(off)], flush=True)
    put(HERE / "projections.json", result)
    put(HERE / "challenge_lock.json", seal())


def seal():
    if read(BASE / "lock.json") != lock():
        raise ValueError("original study")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in (
            BASE / "lock.json",
            BASE / "bbob.json",
            BASE / "bits.json",
            HERE / "projections.json",
            Path(__file__),
        )
    }


def test_new():
    if seal() != read(HERE / "challenge_lock.json"):
        raise ValueError("resampling")
    controls = read(HERE / "projections.json")
    results = {}
    for name, cls, count, dims, start in (
        ("bbob", Black, 24, (5, 20, 40), 26),
        ("bits", Bits, 17, (20, 40), 12),
    ):
        for off in (False, True):
            rows = defaultdict(list)
            methods = [
                "original",
                "near",
                "far",
                "equal",
                "peer",
                "model",
                "chosen",
                "unconditional",
                "shift",
                "simple",
                "full",
            ]
            extras = {k: controls[str(off)][k] for k in ("simple", "full")}
            with source.patch.dict(VAR, extras):
                for i, d, s in product(
                    range(1, count + 1), dims, range(start, start + 5)
                ):
                    task = cls(i, d, s)
                    design = choices(d, 2760000 + i * 10000 + (d + 1) * 100 + s, off)
                    for rev in (False, True):
                        row = {}
                        trigger = None
                        for k in methods:
                            v, g, _ = solve(k, task, rev, off, design)
                            if g is not None:
                                if trigger is not None and trigger != g:
                                    raise ValueError("gate")
                                trigger = g
                            row[k] = v
                        rows[i].append((row, trigger, 0))
            w = dict(
                units={k: summary(g) for k, g in rows.items()},
                overall=summary(sum(rows.values(), [])),
            )
            print(
                name,
                off,
                w["overall"]["trigger"],
                {k: t["mean"] for k, t in w["overall"]["all"].items()},
                flush=True,
            )
            results[str((name, off))] = w
    put(HERE / "counterfactual.json", results)


if __name__ == "__main__":
    if sys.argv[1] == "train":
        fit_ablations()
    elif sys.argv[1] == "test":
        test_new()
    else:
        raise ValueError("phase")
