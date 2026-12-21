"""Audit order ten without restricting the third square to be a mate."""

from itertools import combinations
from collections import Counter
from incidence.lines import lines
from combinatorics.symbol_cover import check, score
from combinatorics.rectangles import pairs

ALL = (1 << 100) - 1


def packing(masks):
    def branch(candidates):
        yield ()
        for i, p in enumerate(candidates):
            for tail in branch([q for q in candidates[i + 1 :] if not p & q]):
                yield (p,) + tail

    return list(branch(list(masks)))


def near(a, b, free, minimum, maxcost, after):
    # A nonzero-cost colour line. A duplicate in A or in B is irreversible.
    allowed = [(free >> (10 * i)) & 1023 for i in range(10)]

    def dfs(i, used, x, y, fee, mask):
        if i == 10:
            if fee > minimum or (fee == minimum and mask > after):
                yield fee, mask
            return
        opts = allowed[i] & ~used
        while opts:
            bit = opts & -opts
            opts ^= bit
            pos = 10 * i + bit.bit_length() - 1
            u, w = 1 << a[pos], 1 << b[pos]
            new = fee + bool(x & u) + bool(y & w)
            if new <= maxcost:
                yield from dfs(i + 1, used | bit, x | u, y | w, new, mask | (1 << pos))

    yield from dfs(0, 0, 0, 0, 0, 0)


def search(a, b, budget):
    if not 0 <= budget <= 9 or check([a, b, b]) != 10:
        raise ValueError("pair")
    allpacks = packing(m for _, m in near(a, b, ALL, 0, 0, 0))
    visits = Counter()
    ans = Counter()

    def solve(free, left, room, low, last):
        visits[left] += 1
        if left == 0:
            if free:
                raise ValueError("nonempty")
            ans[budget - room] += 1
            return
        for cost, mask in near(a, b, free, low, room // left, last):
            solve(free ^ mask, left - 1, room - cost, cost, mask)

    for pack in allpacks:
        left = 10 - len(pack)
        if left <= budget:
            solve(ALL ^ sum(pack), left, budget, 1, 0)
    return dict(pack=Counter(map(len, allpacks)), nodes=visits, defects=ans)
