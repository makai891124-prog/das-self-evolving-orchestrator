"""Prospective follow-up. Only constructors and structural labels in the audit."""

from functools import lru_cache
from hashlib import sha256
from random import Random

import ioh
import numpy as np

from . import panels47 as base, reserve47, panels48 as first

SIZES = dict.fromkeys(first.SIZES, 3)
identity, key, unused = first.identity, first.key, first.unused


@lru_cache(None)
def allocation():
    old, remaining = first.allocation()
    supply = tuple(index for key in sorted(old) for index in old[key])
    assert len(set(supply)) == 290 and not set(supply).intersection(remaining)
    rows = list(remaining)
    Random(482271).shuffle(rows)
    demands = {}
    for b, sizes in enumerate(((4, 5, 5), (5, 5, 6))):
        for i, n in enumerate(sizes):
            for c in range(5):
                demands[b, i, c] = tuple(rows.pop() for _ in range(n))
    assert len(rows) == 2
    return demands, supply


class Assignment(first.Assignment):
    width = 5

    def __init__(self, i, b, c, seed):
        demands, pool = allocation()
        self.requests = demands[b, i, c]
        self.d = self.width * len(self.requests)
        self.options = tuple(Random(seed).sample(pool, 32 * len(self.requests)))
        self.reset()

    def decode(self, q):
        slots = base.Star.decode(self, q)
        return [self.options[32 * i + k] for i, k in enumerate(slots)]


class Boxes(base.Star):
    def __init__(self, slot, b, c):
        self.width = 4 + 2 * b
        self.d = (12 + slot) * self.width
        self.size = (1 << self.width) - 1
        instance = 126500 + (4 * b + slot) * 600 + c * 100
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            instance, 12 + slot, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0)
        assert np.all(self.problem.bounds.ub == self.size)


def build(tag, i, b, c, seed):
    slot = i + b
    if tag == "assignment":
        return Assignment(i, b, c, seed)
    if tag == "bbob":
        return base.RT.Black((2, 8, 13, 21)[slot], (10, 13)[b], 52450 + 10 * b + c)
    if tag == "star":
        return Boxes(slot, b, c)
    return first.build(tag, slot, b, c, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 1633000000 + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [base.Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (10, 13)[b] if tag == "bbob" else obj.d
            design = base.v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def labels(tag, obj):
    if tag != "assignment" or obj.width == 4:
        yield from first.labels(tag, obj)
        return
    yield "identity", key(tag, obj)
    assert len(set(obj.options)) == len(obj.options)
    assert set(obj.options) <= set(allocation()[1])
    for index in obj.requests:
        yield "demand", index
    yield "supply", frozenset(obj.options)
    for n in range(32):
        word = [5 if int(x) else -5 for x in format(n, "05b")]
        assert obj.decode(word * len(obj.requests)) == list(obj.options[n::32])


def audit():
    construction = set()
    roots = []
    prior = 0
    for panel in (
        base.panels43,
        base.panels44,
        base.reserve44,
        base.panels45,
        base.reserve45,
        base.panels46,
        base.reserve46,
        base,
        reserve47,
        first,
    ):
        for tag in panel.SIZES:
            for b in (0, 1):
                for _, task, s in panel.fresh(tag, b, False, False):
                    roots.append(s)
                    for c in range(5):
                        obj = task(c, 0)[3]
                        construction.update(labels(tag, obj))
                        unused(obj)
                        prior += 1
    assert sum(h[0] == "identity" for h in construction) == prior == 3990 + 520
    old_groups = len(roots)
    digest = sha256()
    for tag in SIZES:
        for b in (0, 1):
            variants = [
                fresh(tag, b, off, flip)
                for flip in (False, True)
                for off in (False, True)
                if tag != "bbob" or not flip
            ]
            for group in zip(*variants, strict=True):
                assert len({(idx, s) for idx, _, s in group}) == 1
                roots.append(group[0][2])
                for c in range(5):
                    rows = [task(c, 10 + c if c else 0) for _, task, _ in group]
                    obj = rows[0][3]
                    for label in labels(tag, obj):
                        assert label not in construction, (tag, b, c, label[0])
                        construction.add(label)
                    identity_key = key(tag, obj)
                    digest.update((identity_key + "\n").encode())
                    for row in rows:
                        assert key(tag, row[3]) == identity_key
                        unused(row[3])
                    left, right = rows[0][4], rows[1][4]
                    assert left[:2] == right[:2] and left[2] != right[2]
                    if tag != "bbob":
                        for orig, rev in zip(rows[:2], rows[2:], strict=True):
                            assert all(
                                np.array_equal(x, -np.asarray(y))
                                for x, y in zip(orig[4], rev[4], strict=True)
                            )
    roots.sort()
    assert min(y - x for x, y in zip(roots, roots[1:])) >= 30000
    n = len(roots) - old_groups
    assert n == 2 * sum(SIZES.values()) == 78
    assert sum(h[0] == "identity" for h in construction) == prior + 5 * n
    assert sum(h[0] == "demand" for h in construction) == 290 + 150
    return dict(previous=prior, groups=n, targets=4 * n, digest=digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
