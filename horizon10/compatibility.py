"""Cut the cost-one capacity by mutual compatibility. For maximal zero
packings use two independent exact enumerations of residual colourings."""

from horizon10.trade import ALL, bundles, seed, near, packing, pairs, put
from horizon10.certificate import read_bound
from collections import Counter
from pathlib import Path
import sys


def compatible(masks):
    return max(map(len, packing(masks)))


def transverse(masks):
    # Hitting cells, a dual upper bound on the packing.
    if not masks:
        return 0
    weights = Counter((1 << i) for m in masks for i in range(100) if m >> i & 1)
    first = min(
        masks, key=lambda z: sum(bool(z & w) for w in weights if weights[w] > 1)
    )
    branches = {tuple(q for q in masks if not q & v) for v in weights if v & first}
    return 1 + min(
        transverse(t) for t in branches if not any(set(s) < set(t) for s in branches)
    )


def census(x, y, free):
    # Place the class covering the first free cell. The final classes are
    # unordered. Require strictly positive cost for every remaining class.
    from functools import lru_cache

    def cost(m):
        return 20 - sum(len({s[i] for i in range(100) if m >> i & 1}) for s in (x, y))

    lines = list(near(x, y, free, 0, 18, 0))

    @lru_cache(None)
    def visit(rest):
        if not rest:
            return {0: 1}
        bit = rest & -rest
        if rest.bit_count() == 10:
            w = cost(rest)
            return {w: 1} if w else {}
        h = Counter()
        for c, m in lines:
            if c and bit & m and m & rest == m:
                for q, n in visit(rest ^ m).items():
                    h[c + q] += n
        return dict(h)

    return visit(free)


def independent(x, y, free):
    # Assign columns to labelled colours row by row. First row canonical.
    from itertools import permutations

    cols = [[c for c in range(10) if free >> (r * 10 + c) & 1] for r in range(10)]
    k = len(cols[0])
    h = Counter()

    def walk(r, used, u, v):
        if r == 10:
            costs = [20 - a.bit_count() - b.bit_count() for a, b in zip(u, v)]
            if min(costs) > 0:
                h[sum(costs)] += 1
            return
        for perm in [cols[0]] if not r else permutations(cols[r]):
            if any(t >> c & 1 for c, t in zip(perm, used)):
                continue
            walk(
                r + 1,
                [t | 1 << c for c, t in zip(perm, used)],
                [t | 1 << x[10 * r + c] for c, t in zip(perm, u)],
                [t | 1 << y[10 * r + c] for c, t in zip(perm, v)],
            )

    walk(0, [0] * k, [0] * k, [0] * k)
    return dict(h)


def beyond(x, y, W, zero, limit):
    # Check every way to use fewer than the maximal number of zero-cost lines.
    # Split at the next cheapest positive class. Enumerate it just once in
    # lexicographic (cost,mask) order. Cached cost 1/2 masks are prefiltered.
    cheap = sorted((c, m) for c, m in near(x, y, ALL, 0, 2, 0) if c)
    result = Counter()
    seen = Counter()

    def dfs(free, left, low, last, room, k):
        if room < low * left:
            return
        seen[left] += 1
        if left == 0:
            if free:
                raise ValueError("uncovered")
            result[k, limit - room] += 1
            return
        high = room // left
        if high <= 2:
            possible = (
                (c, m)
                for c, m in cheap
                if (c, m) > (low, last) and c <= high and m & free == m
            )
        else:
            possible = near(x, y, free, low, high, last)
        for c, m in possible:
            dfs(free ^ m, left - 1, c, m, room - c, k)

    top = max(map(len, zero))
    for z in zero:
        k = len(z)
        if k == top:
            continue
        t = 10 - k
        available = compatible([m for c, m in W if c == 1 and m & sum(z) == 0])
        if 2 * t - available <= limit:
            dfs(ALL ^ sum(z), t, 1, 0, limit, k)
    return dict(
        limit=limit, visits=seen, solutions=[[*k, v] for k, v in sorted(result.items())]
    )


def inspect(x, y, label):
    W = list(near(x, y, ALL, 0, 1, 0))
    zero = packing(m for c, m in W if c == 0)
    most = max(map(len, zero))
    fee = 100 - pairs(x, y)
    hist = Counter()
    details = []
    for pack in zero:
        left = ALL ^ sum(pack)
        good = [m for c, m in W if c == 1 and m & left == m]
        k = len(pack)
        p = compatible(good)
        hit = transverse(tuple(good))
        if not p <= hit <= len(good):
            raise ValueError("dual gap")
        hist[k, len(good), p, hit] += 1
        if k == most:
            a = census(x, y, left)
            print(label, k, len(good), p, hit, min(a), sum(a.values()), flush=True)
            if a != independent(x, y, left):
                raise ValueError("colour count")
            details.append(
                dict(
                    scores={300 - fee - d: n for d, n in sorted(a.items())},
                    count=sum(a.values()),
                )
            )
    return dict(
        label=label,
        h=fee,
        zero=most,
        profile=[[*q, hist[q]] for q in sorted(hist)],
        maximal_size=details,
        smaller=beyond(x, y, W, zero, 11 if fee else 9),
    )


def main(path):
    x, y, z = seed(path)
    versions = bundles(x)
    result = [inspect(x, y, "AB")]
    for a in read_bound()["freed"]:
        i = a["pair"][0]
        result.append(inspect(versions[i], y, i))
    put(Path(__file__).with_suffix(".json"), result)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
