"""Post-evaluation intervention. Read-only counterfactuals reuse one physical trajectory table."""

# Initialize numerical modules before importing the chain of archived controllers on Windows spawn.
import numpy as np
import sklearn, networkx, ioh
from .observe43.blind import *
from .review42 import count


def probe(history, row):
    cols, w = policy()
    last = w["stages"][-1]
    old = row["q"] * 5
    s = row["score"]

    def decide(x):
        a = select43(last["models"]["self"], x)
        g = select43(last["gate"], x)
        return (a if g else old, g, a)

    X, y = arrays(raw(history))
    x = encode(observe(cols, X, y))
    main, g, a = decide(x)
    assert [main, g, a] == [row[k] for k in ("plan", "enabled", "raw")]

    def test(z):
        k, h, b = decide(z)
        return [k, h, b, cmp(s[k], s[main]), cmp(s[k], s[old]), cmp(s[b], s[a])]

    # Only the observation is changed. The physical actions, history and all 16 potential outcomes are fixed.
    z = encode(observe(cols, -X, y))
    changed = [j for j, v in enumerate(z) if v != x[j]]
    edits = []
    for j in changed:
        alt = x.copy()
        alt[j] = z[j]
        turn = test(alt)
        if turn[0] != main:
            edits.append([j, turn[0], turn[3]])
    return dict(
        baseline=main,
        gate=g,
        raw_plan=a,
        negate=test(z),
        permute=test(encode(observe(cols, X[:, ::-1], y))),
        rotate_loss=test(encode(observe(cols, X, np.roll(y, 1, axis=0)))),
        edits=edits,
    )


def replay(tag, b):
    data = read(HERE / f"{tag}{b}.json")
    trials = []
    f = policies()[0]
    for key, records in data.items():
        _, off, flip = map(int, key.split("_"))
        for i, task, s in tasks43.fresh(tag, b, bool(off), bool(flip)):
            pilot = play(f, task(0, 0), None, 0, False)[0]
            for j in range(4):
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                for bare, model in enumerate((fixed(), BASELINE)):
                    start = base(f, pilot, trip, model)[1]
                    ar = Rich(Tape(trip[0], start, s + 800 + j))
                    row = records[4 * i + j][("main", "bare")[bare]]
                    paid, _ = walk(ar, start, row["n"], row["p"])
                    trials.append(
                        dict(index=[tag, key, i, j, bare], **probe(paid, row))
                    )
    print(tag, b, len(trials), flush=True)
    return trials


def summary(rows):
    a = {}
    for name in ("negate", "permute", "rotate_loss"):
        data = [r[name] for r in rows]
        a[name] = dict(
            n=len(rows),
            reassigned=sum(z[0] != r["baseline"] for z, r in zip(data, rows)),
            gate=sum(z[1] != r["gate"] for z, r in zip(data, rows)),
            raw=sum(z[2] != r["raw_plan"] for z, r in zip(data, rows)),
            vs_deployed=count(z[3] for z in data),
            vs_old=count(z[4] for z in data),
            vs_raw=count(z[5] for z in data),
        )
    for sign, label in ((-1, "harm"), (1, "help")):
        anyw = [r for r in rows if any(v == sign for j, k, v in r["edits"])]
        tags = Counter(j for r in rows for j, k, v in r["edits"] if v == sign)
        a[label] = dict(
            total=len(anyw), frequency=dict(tags), example=anyw[0] if anyw else None
        )
    a["both"] = sum({-1, 1} <= {v for j, k, v in r["edits"]} for r in rows)
    return a


def examine():
    assert seal43() == read(HERE / "seal.json")
    with ProcessPoolExecutor(max_workers=8) as pool:
        jobs = [
            pool.submit(replay, t, b)
            for t in tasks43.SIZES
            if t != "bbob"
            for b in (0, 1)
        ]
        rows = [r for job in jobs for r in job.result()]
    assert len(rows) == 3712
    return dict(
        sha=digest(rows),
        results={
            f"{m}_{arm}": summary(
                [
                    r
                    for r in rows
                    if r["index"][1].endswith(str(m)) and r["index"][-1] == arm
                ]
            )
            for m in (0, 1)
            for arm in (0, 1)
        },
    )


if __name__ == "__main__":
    put(SRC / "lens43.json", examine())
