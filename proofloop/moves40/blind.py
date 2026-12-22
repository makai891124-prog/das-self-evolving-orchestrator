"""Budgeted deployment and separately metered counterfactuals."""

from .panel import *


def onebit(b, j):
    return tuple(-x if i == j else x for i, x in enumerate(b))


def retry(row, start, seed):
    if row[0] == "bbob":
        return view(extend(row, start, "near", seed)[0])
    obj = row[3]
    obj.reset()
    seen = {x for y, x in start}
    history = list(start)
    for t, rv in enumerate(seeds(len(start[0][1]), seed, 54 - len(start))):
        b = state40(history, t)[0]
        js = sorted(range(len(rv)), key=lambda i: -abs(rv[i]))
        z = next((x for x in (onebit(b, i) for i in js) if x not in seen), None)
        if z is None:
            z = propose("random", history, rv, t, row[0])
            for j in range(12):
                if z not in seen:
                    break
                z = propose(
                    "random",
                    history,
                    seeds(len(rv), seed + 91000 + 100 * t + j, 1)[0],
                    t,
                    row[0],
                )
        assert z not in seen
        y, x = obj.buy(list(z))
        assert z == tuple(x)
        history.append((y, z))
        seen.add(z)
    assert len(seen) == 54
    query_meter(row, 54 - len(start))
    return view(history)


def inspect40(row, a, step, lex, seed, t):
    tag = row[0]
    y, x = step
    paid = {v for _, v in a} | {x}
    worst = a + ((max(v for v, z in a) + 1, x),)
    fresh = a + (step,)
    menus = []
    for state in (a, worst, fresh):
        opts = set()
        for rv in seeds(len(x), seed + 670000, 2):
            for code in lex:
                proposal = apply40(
                    code,
                    state,
                    seeds(len(x), seed, 1)[0] if code.get("hold") else rv,
                    t + 1,
                    tag,
                )
                if proposal not in paid:
                    opts.add(proposal)
        menus.append(opts)
    b = state40(fresh, t + 1)[0]
    shell = {onebit(b, j) for j in range(len(b))} - paid if tag != "bbob" else set()
    union = set.union(*menus) | shell
    task = row[3]
    task.reset()
    costs = {p: task.buy(list(p))[0] for p in sorted(union)}
    query_meter(row, len(union))
    incumbent = view(fresh)

    def best(opts):
        return min([incumbent] + [costs[p] for p in opts])

    prev, masked, true = menus
    gain = diff(best(true), best(prev))
    rank = diff(best(true), best(masked))
    win = diff(incumbent, view(a))
    joint = int(win == gain == rank == 1)
    local = diff(best(true), best(shell)) if tag != "bbob" else 0
    wide = int(joint and local > 0)
    record = dict(
        shadow=len(union),
        shell=len(shell),
        before=len(prev),
        after=len(true),
        added=len(true - prev),
        removed=len(prev - true),
        win=win,
        gain=gain,
        rank=rank,
        joint=joint,
        local=local,
        wide=wide,
        damage=int(win == 1 and gain == rank == -1),
        breaks=int(breaks(a, x, t, tag) > 0),
    )
    if joint or record["damage"]:
        record["scores"] = [
            float(f"{z:.8g}")
            for z in [view(a), y, best(prev), best(masked), best(true), best(shell)]
        ]
        record["at"] = len(a) + 1
    return record


def trial40(f, p, trip, bonus, lex, stages, older, raw, seed, check):
    row = trip[0]
    b = base(f, p, trip[:2], fixed())
    start = b[1]
    query_meter(row, len(start))
    x = extract(start)
    n = len(lex)
    picks = [rank_vote(s["weights"], x, n) for s in stages]
    z = picks[-1]
    code = lex[z]
    path, cost, steps = rollout(row, start, code, seed)
    y = view(path)
    assert len(start) + cost["calls"] == 54
    # Only now evaluate forks. Each can use the immutable prefix, paying its full cost.
    full = base(f, p, trip, fixed(), check)
    assert full[1] == start
    losses = [
        y if k == z else view(rollout(row, start, c, seed)[0])
        for k, c in enumerate(lex)
    ]
    refs = {f"c{k}": v for k, v in enumerate(losses)}
    refs["mute"] = losses[rank_vote(stages[-1]["blind"], {"bias": 1}, n)]
    refs["v37"] = view(full[-1])
    refs["local"] = view(extend(row, start, "near", seed)[0])
    refs["retry"] = retry(row, start, seed)
    refs["uniform"] = view(extend(row, start, "random", seed)[0])
    for mode in ("frozen", "reset", "fresh", "single", "noclock"):
        if (
            (mode == "fresh" and not code.get("hold"))
            or (mode == "single" and len(code["left"]) == 1 and "clock" not in code)
            or (mode == "noclock" and "clock" not in code)
        ):
            refs[mode] = y
        else:
            refs[mode] = view(rollout(row, start, code, seed, mode)[0])
    refs["neural"] = view(rollout(row, start, raw, seed)[0])
    old = old_space()
    h, k = arms(old)[rank_vote(older, features(old, start), len(arms(old)))]
    refs["v39"] = view(extend(row, full[h - 1], generator(old, k), seed)[0])
    bare = base(f, p, trip, BASELINE)
    cold = bare[1]
    refs["v31"] = view(bare[-1])
    skip = rank_vote(stages[-1]["weights"], extract(cold), n)
    refs["without37"] = view(rollout(row, cold, lex[skip], seed)[0])
    alt = view(extend(row, cold, "near", seed)[0])
    for method in ("original", "equal", "near"):
        runs = []
        for r in trip + ([bonus] if bonus else []):
            q = Direct(r)
            runs.append(v34.solve(method, q, r[5], r[2], r[4])[0])
            query_meter(r, 18)
        refs[method] = min(runs)
    t = next((j for j, (good, cnt, w) in enumerate(steps[:-1]) if good), None)
    inspect = {}
    if t is not None:
        k = len(start) + t
        inspect = inspect40(row, path[:k], path[k], lex, seed, t)
    return dict(
        pick=z,
        cost=cost,
        prefix=len(start),
        next=inspect,
        delta={k: diff(y, v) for k, v in refs.items()},
        oracle=diff(min(losses), refs["local"]),
        strong=diff(min(losses), refs["retry"]),
        without=diff(refs["without37"], alt),
        stages=[diff(losses[a], refs["local"]) for a in picks],
    )


def run40(tag, batch):
    assert freeze40() == read(HOME40 / "seal.json")
    f = policies()[0]
    lex = vocab()
    plan = read(HOME40 / "selection.json")
    raw = plan["candidates"][plan["raw"]]["code"]
    stages = read(HOME40 / "router.json")
    older = read(ROOT / "router.json")[-1]["weights"]
    results = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            rows = []
            for i, task, seed in inputs40(tag, batch, off, flip):
                p = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(3)]
                    bonus = task(j + 1, 26 + j) if j == (i + batch) % 4 else None
                    result = trial40(
                        f,
                        p,
                        trip,
                        bonus,
                        lex,
                        stages,
                        older,
                        raw,
                        seed + 800 + j,
                        j == 0,
                    )
                    rows.append(dict(i=i, j=j, **result))
            label = f"{batch}_{int(off)}_{int(flip)}"
            results[label] = rows
            print("REACH40", tag, label, digest(rows), flush=True)
    put(HOME40 / (tag + str(batch) + ".json"), results)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        run40(sys.argv[1], int(sys.argv[2]))
    else:
        with ProcessPoolExecutor(max_workers=6) as pool:
            jobs = [pool.submit(run40, t, b) for t in AREAS for b in range(2)]
            for job in jobs:
                job.result()
