"""Rebuild one border match and exhaust every possible remaining Latin square."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

from combinatorics.symbol_cover import arrangements, check
from combinatorics.rectangles import pairs
from incidence.corners import BORDERS, ID
from .trade import seed, PIN

HERE = Path(__file__).resolve().parent
ROWS = (1, 6, 2, 7, 3, 9, 0, 8, 5, 4)
COLS = (9, 3, 5, 2, 8, 1, 7, 0, 6, 4)


def align(path):
    # Permute whole rows and columns, then use the top row to name symbols.
    u, v, w = seed(path)
    # With this ordering of the three source squares, enumerate every
    # origin and common reindexing that already gives the B and C borders.
    from incidence.corners import line, inverse, relative, joint

    target = relative(BORDERS[2], BORDERS[1])
    candidates = {}
    for r in ID:
        for c in ID:
            f, g, k = [line(s, r, c) for s in (u, w, v)]
            left = relative(f, g)
            for rows in joint(left, left, target, target):
                cols = tuple(f[rows[i]] for i in inverse(BORDERS[2]))
                candidates[rows, cols] = sum(k[rows[i]] != cols[i] for i in ID)
    print(
        "initial mismatches", sorted(Counter(candidates.values()).items()), flush=True
    )
    assert candidates[ROWS, COLS] == min(candidates.values()) == 4

    def orient(s):
        t = tuple(s[10 * r + c] for r in ROWS for c in COLS)
        return tuple(t[:10].index(x) for x in t)

    return tuple(map(orient, (v, w, u)))


def solve(a, b, c, S, limit):
    active = [i for i, x in enumerate(a) if x in S]
    total = sum(1 << i for i in active)
    masks = [(total >> (10 * i)) & 1023 for i in ID]
    q = list(a)
    # arrangements() needs just the target border and the active cell masks.
    q[::10] = ID
    fixed = 0
    for t in set(ID) - S:
        pts = [j for j, x in enumerate(a) if x == t]
        fixed += 20 - len({b[j] for j in pts}) - len({c[j] for j in pts})
    groups = [(s, arrangements(q, b, c, 10, s, masks)) for s in sorted(S)]
    groups.sort(key=lambda row: sum(v <= row[1][0][0] + 1 for v, m in row[1]))
    costs = [x[0][0] for _, x in groups]
    scores = Counter()
    best = limit + 1
    answer = None
    count = 0

    def dfs(k, taken, rem):
        nonlocal best, answer, count
        count += 1
        if k == len(groups):
            scores[limit - rem] += 1
            if limit - rem < best:
                best = limit - rem
                answer = tuple(q)
            return
        # Start with the separate minima. For each remaining symbol,
        # raise its minimum if previously selected cells eliminate its cheap lines.
        s, L = groups[k]
        sumlow = sum(costs[k:])
        if sumlow > rem:
            return
        for j in range(k + 1, len(groups)):
            for val, mask in groups[j][1]:
                if sumlow + val - costs[j] > rem:
                    return
                if not taken & mask:
                    sumlow += val - costs[j]
                    break
            else:
                return
        leftover = rem - sumlow + costs[k]
        for cost, mask in L:
            if cost > leftover:
                break
            if not taken & mask:
                m = mask
                while m:
                    i = m.bit_length() - 1
                    m ^= 1 << i
                    q[i] = s
                dfs(k + 1, taken | mask, rem - cost)

    dfs(0, 0, limit - fixed)
    return (
        dict(
            histogram={str(300 - z): v for z, v in sorted(scores.items())},
            nodes=count,
            lines=sum(len(L) for _, L in groups),
        ),
        answer,
    )


def digits(q):
    return "".join(map(str, q))


def main(source):
    a, b, c = align(source)
    assert (b[::10], c[::10]) == BORDERS[1:] and pairs(b, c) == 100
    forced = {i for i in ID if a[10 * i] != i}
    assert forced == {2, 3, 6, 7}
    out = dict(
        seed=PIN,
        rows=list(ROWS),
        columns=list(COLS),
        before=digits(a),
        mandatory=sorted(forced),
        freed=[],
        witnesses={},
    )
    for k in (0, 1, 2, 6):
        for extra in combinations(sorted(set(ID) - forced), k):
            limit = 22 if k == 6 else 24
            r, x = solve(a, b, c, forced | set(extra), limit)
            assert x is not None and check([x, b, c]) == 10
            assert (x[::10], b[::10], c[::10]) == BORDERS and x[:10] == b[:10] == c[
                :10
            ] == ID
            score = str(pairs(x, b) + pairs(x, c) + 100)
            assert score == max(r["histogram"])
            out["witnesses"].setdefault(score, [digits(z) for z in (x, b, c)])
            out["freed"].append(dict(extra=list(extra), floor=300 - limit, **r))
            print(extra, r["histogram"], r["nodes"], flush=True)
    assert out["freed"][-1]["histogram"] == {"278": 1}
    assert set(out["witnesses"]) == {"276", "277", "278"}
    rec = HERE / "border48.json"
    if rec.exists():
        assert out == json.loads(rec.read_bytes())
    else:
        rec.write_text(json.dumps(out, indent=1) + "\n", encoding="utf8")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
