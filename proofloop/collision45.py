"""Post-hoc finite conflict audit. Recompute first-step features before reading labels."""

from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import json
from . import review45 as a, retest45 as b


def collect(job):
    from .duration45.check import (
        fresh,
        episodes,
        early,
        signs,
        read_modes,
        observations,
        features,
        v,
    )

    tag, batch = job
    rows = []
    for (t, k, i, j, bare), tape in episodes(fresh, tag, batch):
        if k[-1] == "1":
            continue
        for name, route in [("cut", 0), ("bare", 1)] if bare else [("main", 0)]:
            paid, n, law, f = early(tape, route)
            v.query_meter(tape.row, 49 - len(tape.start))
            r = signs(paid, n)
            pts, miss = read_modes(tape, paid, n, law, f, r)
            x = features(r, law, (), observations(r, (), pts, miss))
            rows.append(
                dict(
                    arm=name,
                    t=t,
                    key=k,
                    i=i,
                    j=j,
                    r=r,
                    law=law,
                    features=x,
                    shape=tuple(pts.index(z) for z in pts),
                )
            )
    return rows


def group(r, kind):
    if kind == "all":
        return ()
    if kind == "observed":
        return tuple(r["features"])
    if kind == "order":
        return r["law"], tuple(r["r"])
    if kind == "shape":
        return tuple(r["shape"])
    if kind == "law":
        return r["law"]
    if kind == "both":
        return group(r, "order"), group(r, "shape")
    if type(kind) == int:
        return group(r, "order"), r["features"][kind]
    raise ValueError(kind)


def unit(r):
    return r["t"], r["key"][0], r["i"]


def diagnostics(rows, kind):
    cells = defaultdict(list)
    for r in rows:
        cells[group(r, kind)].append(r)

    def optimize(xs):
        return max((sum(int(m in x["support"]) for x in xs), -m) for m in range(4))

    upper = 0
    unique = 0
    held = 0
    fallback = 0
    conflict = 0
    disjoint = 0
    for xs in cells.values():
        n, m = optimize(xs)
        upper += n
        unique += int(len(xs) == 1)
        conflict += int(n < len(xs))
        disjoint += sum(
            not set(x["support"]) & set(y["support"]) for x, y in combinations(xs, 2)
        )
        for x in xs:
            train = [y for y in xs if unit(y) != unit(x)]
            if train:
                m = -optimize(train)[1]
            else:
                m = 0
                fallback += 1
            held += int(m in x["support"])
    return dict(
        n=len(rows),
        cells=len(cells),
        singleton=unique,
        conflict=conflict,
        pairs=disjoint,
        upper=upper,
        held=held,
        fallback=fallback,
    )


def analyze(rows, table):
    winners = []
    for r in rows:
        row = table[r["t"], r["key"]][4 * r["i"] + r["j"]][r["arm"]]
        assert tuple(row["r"]) == r["r"] and r["law"] == row["law"]
        w = int(row["win"], 16)
        if w:
            sizes = [(w >> (256 * m) & ((1 << 256) - 1)).bit_count() for m in range(4)]
            support = [m for m, k in enumerate(sizes) if k]
            winners.append(
                dict(
                    **r,
                    sizes=sizes,
                    support=support,
                    chosen=a.ALL[row["codes"]["joint"]][0],
                    necessary=not w & a.MONO
                )
            )
    notes = []
    for r, s in combinations(winners, 2):
        if group(r, "order") == group(s, "order") and not set(r["support"]) & set(
            s["support"]
        ):
            notes.append(
                dict(
                    left=r,
                    right=s,
                    differences=[
                        j
                        for j, (u, v) in enumerate(zip(r["features"], s["features"]))
                        if u != v
                    ],
                )
            )
    stats = {
        key: diagnostics(winners, key)
        for key in ("all", "law", "order", "shape", "both", "observed")
    }
    candidates = {str(j): diagnostics(winners, j) for j in range(17, 27)}
    return dict(
        opportunities=len(winners),
        retained=sum(r["chosen"] in r["support"] for r in winners),
        necessary=sum(r["necessary"] for r in winners),
        stats=stats,
        splits=candidates,
        cases=notes,
    )


def run():
    from .restore45.world import parallel

    paid = sum(parallel(collect, [(t, batch) for t in a.SIZES for batch in (0, 1)]), [])
    assert len(paid) == 1440
    table, _ = b.unpack()
    return {
        u: analyze([x for x in paid if x["arm"] == u], table)
        for u in ("main", "cut", "bare")
    }


if __name__ == "__main__":
    report = run()
    blob = (json.dumps(report, sort_keys=True, indent=1) + "\n").encode()
    path = Path(__file__).with_suffix(".json")
    if not path.exists():
        path.write_bytes(blob)
    assert a.load(path) == json.loads(blob)
    print("FIRST45", report["main"]["stats"])
