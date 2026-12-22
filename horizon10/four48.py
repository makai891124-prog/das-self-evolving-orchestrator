"""Keep any four mutually orthogonal coordinates of the public array."""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys
from incidence.corners import BORDERS, ID, inverse, joint, line, parts, relative
from .packing import ALL, near
from .trade import seed


def omitted(groups):
    """Fewest colours whose cheapest lines have to be abandoned."""
    best = len(groups)

    def visit(i, used, skip):
        nonlocal best
        if skip >= best:
            return
        if i == len(groups):
            best = skip
            return
        for mask in groups[i]:
            if not mask & used:
                visit(i + 1, used | mask, skip)
            if skip == best:
                return
        visit(i + 1, used, skip + 1)

    visit(0, 0, 0)
    return best


def align(a, b):
    # h maps new rows to old rows and z maps new columns to old columns.
    for r, c in product(ID, repeat=2):
        f, g = line(a, r, c), line(b, r, c)
        left = relative(f, g)
        if not parts(left):
            continue
        for u, v, w in permutations(BORDERS):
            target = relative(u, v)
            assert parts(target)
            for h in joint(left, left, target, target):
                z = tuple(f[h[i]] for i in inverse(u))
                assert h[0] == r and z[0] == c
                assert all(g[h[i]] == z[v[i]] for i in ID)
                # For each new row i the free colour w[i] must join
                # the cell (i,0) to (0,w[i]). Its name is immaterial.
                yield tuple(sorted((10*h[i]+c, 10*r+z[w[i]]) for i in ID))


def defects(a, b, layouts):
    # No line of cost <= 3 gives a lower bound of four, not an exact price.
    costs = {k: 4 for layout in layouts for k in layout}
    choices = {k: [] for k in costs}
    targets = [set() for _ in range(100)]
    for i, j in costs:
        targets[i].add(j)
    for fee, mask in near(a, b, ALL, 0, 3, 0):
        bits = mask
        while bits:
            bit = bits & -bits
            bits -= bit
            i = bit.bit_length() - 1
            for j in targets[i]:
                if not mask >> j & 1:
                    continue
                k = i, j
                if fee < costs[k]:
                    costs[k], choices[k] = fee, []
                if fee == costs[k]:
                    choices[k].append(mask)
    for layout in layouts:
        small = [choices[k] for k in layout if 1 <= len(choices[k]) <= 24]
        yield sum(costs[k] for k in layout) + omitted(sorted(small, key=len))


def run(path):
    rows = [(i//10, i%10, *t) for i, t in enumerate(zip(*seed(path)[:3]))]
    assert len(rows) == 100
    usable = [
        subset for subset in combinations(range(5), 4)
        if all(len({(row[j], row[k]) for row in rows}) == 100
               for j, k in combinations(subset, 2))
    ]
    assert len(usable) == 2
    raw = 0
    counts = Counter()
    for subset in usable:
        for i, j, k, l in permutations(subset):
            if k > l:  # both output roles are already permuted in align()
                continue
            ordered = sorted(rows, key=lambda x: (x[i], x[j]))
            a, b = (tuple(row[t] for row in ordered) for t in (k, l))
            layouts = list(align(a, b))
            raw += len(layouts)
            counts.update(defects(a, b, set(layouts)))
    print(usable, raw, sum(counts.values()), sorted(counts.items()))
    assert raw == 47520
    assert counts == {14: 18, 15: 54, 16: 108, 17: 324, 18: 432,
                      19: 342, 20: 414, 21: 270, 22: 18}


if __name__ == "__main__":
    run(Path(sys.argv[1]))
