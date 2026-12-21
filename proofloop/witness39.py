"""After unsealing, replay the four-action envelope and reconstruct strict and negative examples."""

from .joint.blind import *
from .review39 import count


def explain(space, r, start, answer, seed, step):
    y, x = answer
    old = view(start)
    known = {z for _, z in start} | {x}
    m = []
    for state in (
        start,
        start + ((max(v for v, _ in start) + 1, x),),
        start + (answer,),
    ):
        m.append(
            {
                propose(generator(space, i), state, rv, step + 1, r[0])
                for i in range(2)
                for rv in seeds(len(x), seed + 670000, 2)
            }
            - known
        )
    r[3].reset()
    cost = {z: r[3].buy(list(z))[0] for z in sorted(set.union(*m))}
    results = [min([old, y] + [cost[z] for z in a]) for a in m]
    joint = int(y < old - 1e-9 and all(results[2] < z - 1e-9 for z in results[:2]))
    return dict(
        before=float(f"{old:.8g}"),
        sample=float(f"{y:.8g}"),
        next=[float(f"{y:.8g}") for y in results],
        size=list(map(len, m)),
        union=len(cost),
        joint=joint,
        step=len(start) + 1,
        gain=diff(results[2], results[0]),
        information=diff(results[2], results[1]),
    )


def rerun(tag):
    f = policies()[0]
    space = read(ROOT / "space.json")
    stages = read(ROOT / "router.json")
    examples = read(SRC / "review39.json")["examples"]
    output = {}
    keep = {}
    for batch in (0, 1):
        for key39, items in read(ROOT / (tag + str(batch) + ".json")).items():
            _, off, flip = map(int, key39.split("_"))
            evidence = []
            for i, task, s in inputs39(tag, batch, bool(off), bool(flip)):
                p = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    item = items[4 * i + j]
                    assert (item["i"], item["j"]) == (i, j)
                    seed = s + 800 + j
                    rows = [task(j + 1, 11 + 5 * u + j) for u in range(3)]
                    r = rows[0]
                    chosen, b, cost, picks = execute(
                        f, p, rows, space, stages, fixed(), seed
                    )
                    assert cost == item["cost"] and picks[-1] == item["pick"]
                    v = view(chosen)
                    h, k = arms(space)[picks[-1]]
                    prefix = b[h - 1]
                    scores = []
                    for a, (t, program) in enumerate(arms(space)):
                        score = (
                            v
                            if a == picks[-1]
                            else view(
                                extend(r, b[t - 1], generator(space, program), seed)[0]
                            )
                        )
                        assert diff(v, score) == item["delta"]["arm" + str(a)]
                        scores.append(score)
                    near, ncost = extend(r, prefix, "near", seed)
                    ref = view(near)
                    assert diff(v, ref) == item["delta"]["local"]
                    short = ref if h == 2 else view(extend(r, b[1], "near", seed)[0])
                    assert diff(min(scores), view(b[2])) == item["oracle"]
                    evidence.append(
                        dict(
                            four=diff(min(scores), ref),
                            fixed_local=diff(min(scores), short),
                            same_timing=diff(min(scores[h - 2 :: 2]), ref),
                            local_over_three=diff(short, view(b[2])),
                            local_fallback=ncost["fallback"],
                            direct=ncost["improvements"],
                        )
                    )
                    for name in ("joint_" + tag, "lost_future_" + tag):
                        if examples.get(name) != [tag, key39, i, j]:
                            continue
                        step = cost["first"]
                        idx = len(prefix) + step
                        info = explain(space, r, chosen[:idx], chosen[idx], seed, step)
                        for a in ("joint", "gain", "information"):
                            assert info[a] == item["next"][a]
                        assert info["union"] == item["next"]["shadow"]
                        keep[name] = dict(case=examples[name], **info)
            output[key39] = {
                k: (
                    sum(d[k] for d in evidence)
                    if k in ("local_fallback", "direct")
                    else count(d[k] for d in evidence)
                )
                for k in evidence[0]
            }
    return dict(results=output, witnesses=keep)


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor

    assert freeze() == read(ROOT / "freeze.json")
    with ProcessPoolExecutor(max_workers=4) as pool:
        data = dict(zip(DOMAINS, pool.map(rerun, DOMAINS), strict=True))
    totals = {}
    for side in (0, 1):
        parts = [
            p
            for d in data.values()
            for k, p in d["results"].items()
            if k.endswith(str(side))
        ]
        totals[str(side)] = {
            k: (
                sum(p[k] for p in parts)
                if type(parts[0][k]) == int
                else list(map(sum, zip(*(p[k] for p in parts))))
            )
            for k in parts[0]
        }
    print(totals, flush=True)
    put(SRC / "witness39.json", dict(totals=totals, domains=data))
