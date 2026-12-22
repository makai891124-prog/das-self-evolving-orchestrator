"""Audit the reachable set and optional raw search logs, using Python 3.10+."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
from horizon10.relay50 import base, component, legal, linked, load_raw, scores

HERE = Path(__file__).with_suffix(".json")


def verify_graph(data):
    pool = data["pool"]
    item = data["walk"]
    states = [tuple(pool[i] for i in ids) for ids in item["states"]]
    assert len(states) == len(set(states)) == 96
    assert states[0] == tuple(base["start"]) and states[30] == tuple(base["end"])
    for q in states:
        legal(q)
        assert sum(scores(q)) >= 269
    assert {i for i, q in enumerate(states) if q[1] != states[0][1]} == {64}
    assert {i for i, q in enumerate(states) if min(scores(q)) >= 90} == {0, 30}
    assert max(sum(scores(q)) for q in states) == 271
    keys = {(k, s) for q in states for k, s in enumerate(q)}
    assert len(keys) == len(set(pool)) == 83
    assert Counter(k for k, g in keys) == {0: 33, 1: 2, 2: 48}
    # One exhaustive completion list is required for each pair of fixed boards.
    cells = {}
    for i, q in enumerate(states):
        for k in range(3):
            cells.setdefault((k, q[:k] + q[k + 1 :]), []).append(i)
    groups = item["groups"]
    assert len(groups) == len(cells) == 178
    assert {(k, tuple(ids)) for k, n, *ids in groups} == {
        (k, tuple(ids)) for (k, q), ids in cells.items()
    }
    assert item["size"] == [96, 178, sum(g[1] for g in groups)]
    adj = linked(states)
    assert adj[64] == {41}
    assert len({scores(q) for q in states}) == 45
    twins = [i for i, q in enumerate(states) if scores(q) == (91, 91, 87)]
    assert twins == [9, 13, 17, 41] and [len(adj[i]) for i in twins] == [25, 24, 24, 4]
    assert [(i, j) for i in twins for j in adj[i] if states[i][1] != states[j][1]] == [
        (41, 64)
    ]
    assert sum(a != b for a, b in zip(states[0][1], states[64][1])) == 16
    for a, b in zip([0, 9, 41], [9, 41, 64]):
        assert b in adj[a]
    assert [scores(states[i]) for i in [9, 41, 64]] == [
        (91, 91, 87),
        (91, 91, 87),
        (90, 91, 88),
    ]
    for floor, n, e in [
        (90, 1, 0),
        (89, 20, 66),
        (88, 37, 156),
        (87, 73, 356),
        (86, 94, 482),
        (85, 95, 491),
        (84, 96, 515),
    ]:
        allowed = {i for i, q in enumerate(states) if min(scores(q)) >= floor}
        reachable = component(adj, allowed)
        assert (
            len(reachable) == n
            and sum(len(adj[i] & reachable) for i in reachable) == 2 * e
        )
        assert (64 in reachable) == (floor <= 87)
    original = component(
        adj, {i for i, q in enumerate(states) if sum(scores(q)) >= 270}
    )
    returning = {i for i, q in enumerate(states) if sum(scores(q)) >= 270} - original
    assert returning == {45, 63, 66, 89}
    print(
        "reachable",
        len(states),
        "fixed pairs",
        len(cells),
        "B exit",
        adj[64],
        "new states after returning to 270",
        sorted(returning),
    )
    assert all(
        not any(sum(scores(states[j])) >= 270 for j in adj[i]) for i in returning
    )
    routes = [[0, 12, 45], [0, 5, 37, 63], [0, 12, 46, 66], [0, 12, 46, 66, 75, 86, 89]]
    for route in routes:
        assert all(j in adj[i] for i, j in zip(route, route[1:]))
    return sorted(str(k) + q for k, q in keys)


def locate(folder, names):
    for name in names:
        path = folder / name
        if path.exists():
            return path
    raise FileNotFoundError(names[0])


def near(folder, keys):
    path = locate(folder, ["near.txt", "near4b.0.269.4.300.txt"])
    expected = [(key, t) for key in keys for t in range(3) if t != int(key[0])]
    seen = []
    candidates = []
    totals = [0] * 5
    masks = Counter()
    nodes = 0
    lines = iter(path.read_text(encoding="utf8").splitlines())
    for line in lines:
        tag, name, t = line.split()
        assert tag == "case"
        s = int(name[0])
        t = int(t)
        seen.append((name, t))
        fixed = name[1:]
        found = set()
        count = [0] * 5
        for row in lines:
            fields = row.split()
            if fields[0] == "stop":
                nodes += int(fields[1])
                assert list(map(int, fields[2:])) == count
                break
            loss = int(fields[0])
            other = fields[1]
            assert other not in found
            found.add(other)
            q = list(base["start"])
            q[s] = fixed
            q[t] = other
            legal(q)
            assert len(set(zip(fixed, other))) == 100 - loss
            row_loss = tuple(
                sorted(
                    10 - len({x for x, y in zip(fixed, other) if y == v})
                    for v in "0123456789"
                )
            )
            form = tuple(i for i in row_loss if i)
            assert form in [(), (1, 1), (1, 1, 1), (1, 1, 1, 1), (1, 1, 2), (2, 2)]
            masks["".join(map(str, form))] += 1
            totals[loss] += 1
            count[loss] += 1
            candidates.append((s, t, loss))
        else:
            raise ValueError("unfinished support search")
    assert seen == expected
    assert totals == [0, 0, 4, 59, 2611]
    return (
        dict(
            nodes=nodes,
            totals=totals,
            patterns=dict(masks),
            digest=sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
        ),
        candidates,
    )


def extension(folder, candidates):
    lines = (folder / "full.10.txt").read_text().splitlines()
    totals = [0] * 5
    for row, (s, t, loss) in zip(lines, candidates, strict=True):
        fields = row.split()
        assert fields[0] == "branch" and list(map(int, fields[1:4])) == [s, t, loss]
        assert len(fields) == 6 and fields[5] == "0"
        totals[loss] += int(fields[4])
    return totals


def raw(folder):
    scans = {}
    for shape in ["0.16.16", "1.16.16", "2.16.16", "1.4.4", "1.5.16"]:
        path = locate(folder, [f"a.{shape}.txt", f"s.{shape}.txt"])
        first, last = path.read_text().splitlines()
        assert first.startswith("final ") and last.startswith("buckets ")
        indices = [int(x) for x in first.split()[1:]]
        assert indices[:3] == list(map(int, shape.split(".")))
        counts = list(map(int, last.split()[1:]))
        assert len(counts) == 31 and indices[-3:] == [sum(counts), sum(counts[:29]), 0]
        scans[shape] = indices[3:]
    return scans


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pack", type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--graph", type=Path)
    parser.add_argument("--near", type=Path)
    args = parser.parse_args()
    if args.pack:
        pool = []
        walk = load_raw(args.pack, 0, 269, pool)
        data = {"pool": pool, "walk": walk}
    else:
        data = json.loads(HERE.read_text(encoding="utf8"))
    keys = verify_graph(data)
    if args.pack or args.replay:
        d = args.pack or args.replay
        regenerated, items = near(d, keys)
        check = {
            "near": regenerated,
            "extension_nodes": extension(d, items),
            "raw": raw(d),
        }
        if args.pack:
            data.update(check)
            HERE.write_text(
                json.dumps(data, separators=(",", ":")) + "\n", encoding="utf8"
            )
        else:
            assert all(data[k] == v for k, v in check.items())
    if args.replay or args.graph:
        assert (
            load_raw(args.replay or args.graph, 0, 269, data["pool"][:]) == data["walk"]
        )
        print("graph replay verified")
    if args.near:
        computed, _ = near(args.near, keys)
        assert computed == data["near"]
        print("partner replay verified")
    print(
        "recorded partner counts",
        data["near"]["totals"],
        "recorded extension visits",
        sum(data["extension_nodes"]),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    main()
