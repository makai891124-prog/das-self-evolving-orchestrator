"""Recompute the one-square graph and compare it with the exhaustive matching runs."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

path = Path(__file__).with_suffix(".json")
base = json.loads(path.with_name("advance50.json").read_text(encoding="utf8"))
D = "0123456789"
borders = [D, "0214367895", "0341275968"]


def scores(t):
    return tuple(len(set(zip(a, b))) for a, b in combinations(t, 2))


def legal(t):
    assert len(t) == 3
    for a, p in zip(t, borders):
        assert len(a) == 100 and a[:10] == D and a[::10] == p
        for i in range(10):
            assert (
                "".join(sorted(a[i::10]))
                == "".join(sorted(a[10 * i : 10 * i + 10]))
                == D
            )


def load_raw(directory, floor, total, pool):
    lines = (directory / f"walk.{floor}.{total}.txt").read_text().splitlines()
    assert lines[-1].startswith("done ")
    labels = []
    cells = []
    totals = list(map(int, lines[-1].split()[1:]))
    for line in lines[:-1]:
        parts = line.split()
        if parts[0] == "state":
            assert int(parts[1]) == len(labels)
            grids = parts[5:]
            assert list(scores(grids)) == list(map(int, parts[2:5]))
            for g in grids:
                if g not in pool:
                    pool.append(g)
            labels.append([pool.index(g) for g in grids])
        elif parts[0] == "group":
            cells.append(list(map(int, parts[1:])))
        elif parts[0] == "balanced":
            assert lines and len(parts[-1]) == 300
        else:
            raise ValueError(line)
    return {
        "floor": floor,
        "total": total,
        "states": labels,
        "groups": cells,
        "size": totals,
    }


def linked(states):
    return [
        {j for j, v in enumerate(states) if sum(a != b for a, b in zip(u, v)) == 1}
        for u in states
    ]


def component(adj, allowed):
    reached = {0}
    while True:
        nxt = reached.union(*(adj[i] & allowed for i in reached))
        if nxt == reached:
            return reached
        reached = nxt


def verify(item, pool):
    floor, total = item["floor"], item["total"]
    states = [tuple(pool[g] for g in ids) for ids in item["states"]]
    assert len(states) == len(set(states))
    assert states[0] == tuple(base["start"]) and tuple(base["end"]) in states
    for t in states:
        legal(t)
        assert min(scores(t)) >= floor and sum(scores(t)) >= total
    # Every ordered pair of unchanged boards must have one completion record.
    expected = set()
    for k in range(3):
        pair = lambda q: q[:k] + q[k + 1 :]
        for p in {pair(t) for t in states}:
            expected.add((k, tuple(i for i, t in enumerate(states) if pair(t) == p)))
    cells = item["groups"]
    assert len(expected) == len(cells)
    assert expected == {(k, tuple(ids)) for k, n, *ids in cells}
    assert item["size"] == [len(states), len(cells), sum(c[1] for c in cells)]
    adj = linked(states)
    assert component(adj, set(range(len(states)))) == set(range(len(states)))
    balanced = [v for v in states if min(scores(v)) >= 90]
    assert set(balanced) == {tuple(base["start"]), tuple(base["end"])}
    hist = Counter((min(scores(t)), sum(scores(t))) for t in states)
    print(
        "gates",
        floor,
        total,
        "states/groups/visits",
        item["size"],
        "edges",
        sum(map(len, adj)) // 2,
        "histogram",
        sorted(hist.items()),
    )
    start, finish = tuple(base["start"]), tuple(base["end"])
    pivot = states.index((start[0], start[1], finish[2]))
    target = states.index(finish)
    assert adj[0] & adj[target] == {pivot}
    assert all(t[1] == start[1] for t in states)
    paths = {0: [0]}
    frontier = [0]
    for i in frontier:
        for j in sorted(adj[i] - {pivot}):
            if j not in paths:
                paths[j] = paths[i] + [j]
                frontier.append(j)
    routes = {
        (0, 270): [0, 3, 9, 7],
        (89, 269): [0, 3, 15, 11],
        (88, 270): None,
        (89, 270): None,
    }
    if (floor, total) in routes:
        assert paths.get(target) == routes[floor, total]
    print("removed", pivot, "detour", paths.get(target))
    if target in paths:
        print("scores", [scores(states[i]) for i in paths[target]])
    return states


def check_unlocked():
    q = tuple(base["start"])
    for axis, g, w in [
        (
            2,
            "0123456789357490821647693128501986730542281769503473028416955698123407923056417864510879238045279361",
            (91, 91, 87),
        ),
        (
            0,
            "0123456789186934205725049873163041879265497256310856387049216410295873738502169487961305429257618430",
            (91, 91, 87),
        ),
        (
            1,
            "0123456789283619740519570486324208563917371428059664903728517369815240857163902490457213685682904173",
            (90, 91, 88),
        ),
    ]:
        q = q[:axis] + (g,) + q[axis + 1 :]
        legal(q)
        assert scores(q) == w and sum(w) == 269
    assert q[1] != base["start"][1]
    print("changed B at total 269 via C, A, B")


def main():
    check_unlocked()
    ap = argparse.ArgumentParser()
    ap.add_argument("--replay", type=Path)
    ap.add_argument("--pack", type=Path)
    ap.add_argument(
        "--cases", nargs="+", default=["0.270", "88.270", "89.270", "89.269"]
    )
    args = ap.parse_args()
    if args.pack:
        pool = []
        cases = [
            load_raw(args.pack, *map(int, tag.split(".")), pool) for tag in args.cases
        ]
        data = {"pool": pool, "cases": cases}
    else:
        data = json.loads(path.read_text(encoding="utf8"))
    pool = data["pool"]
    sets = {}
    for item in data["cases"]:
        f, t = item["floor"], item["total"]
        if args.replay:
            assert load_raw(args.replay, f, t, pool[:]) == item
        sets[f, t] = verify(item, pool)
    for (f, t), states in sets.items():
        adj = linked(states)
        for (ff, tt), smaller in sets.items():
            if ff >= f and tt >= t:
                allowed = {
                    i
                    for i, q in enumerate(states)
                    if min(scores(q)) >= ff and sum(scores(q)) >= tt
                }
                assert {states[i] for i in component(adj, allowed)} == set(smaller)
    if args.pack:
        path.write_text(
            json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n",
            encoding="utf8",
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    main()
