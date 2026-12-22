"""Prospective v48 confirmation. Standalone construction audit never buys a score."""

from functools import lru_cache
from hashlib import sha256
from random import Random
import json

import ioh
import numpy as np
from scipy.optimize import linear_sum_assignment
from sklearn.datasets import load_diabetes

from . import panels47 as base, reserve47

SIZES = dict.fromkeys([*base.SIZES, "assignment"], 4)
unused = base.unused


@lru_cache(None)
def vectors():
    # Only an unlabeled point cloud. No outcome, prediction or clinical task.
    raw = load_diabetes(scaled=False).data
    points = np.rint(1000 * (raw - raw.min(axis=0)) / np.ptp(raw, axis=0))
    points = points.astype(np.int64)
    assert points.shape == (442, 10) and len(np.unique(points, axis=0)) == 442
    points.flags.writeable = False
    return points


@lru_cache(None)
def allocation():
    rows = list(range(len(vectors())))
    Random(481190).shuffle(rows)
    demands = {}
    for b in range(2):
        for i, n in enumerate((6, 6, 7, 8)):
            for c in range(5):
                demands[b, i, c] = tuple(rows.pop() for _ in range(n + b))
    assert len(rows) == 152
    return demands, tuple(rows)


class Assignment(base.Cut42):
    """Select one supplier in each block, then minimize perfect assignment cost."""

    width = 4

    def __init__(self, i, b, c, seed):
        demands, pool = allocation()
        self.requests = demands[b, i, c]
        self.d = self.width * len(self.requests)
        self.options = tuple(Random(seed).sample(pool, 16 * len(self.requests)))
        self.reset()

    def decode(self, q):
        slots = base.Star.decode(self, q)
        return [self.options[16 * i + k] for i, k in enumerate(slots)]

    def buy(self, q):
        self.n += 1
        demand = vectors()[list(self.requests)]
        supply = vectors()[self.decode(q)]
        cost = np.abs(demand[:, None, :] - supply[None, :, :]).sum(axis=2)
        rows, cols = linear_sum_assignment(cost)
        return int(cost[rows, cols].sum()), [5 if x >= 0 else -5 for x in q]

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (10000 * len(self.requests))


def identity(tag, obj):
    if tag == "assignment":
        return (
            obj.requests,
            obj.options,
            sha256(vectors().astype("<i8").tobytes()).hexdigest(),
        )
    return base.identity(tag, obj)


def key(tag, obj):
    return json.dumps([tag, identity(tag, obj)], separators=(",", ":"))


class Boxes(base.Star):
    def __init__(self, slot, b, c):
        self.width = 4 + 2 * b
        self.d = (12 + slot) * self.width
        self.size = (1 << self.width) - 1
        instance = 113700 + (4 * b + slot) * 600 + c * 100
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            instance, 12 + slot, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0)
        assert np.all(self.problem.bounds.ub == self.size)


def build(tag, i, b, c, seed):
    if tag == "assignment":
        return Assignment(i, b, c, seed)
    if tag == "bits":
        return base.Shifted((2, 7, 12, 17)[i], (69, 96)[b], seed)
    if tag == "bbob":
        return base.RT.Black((2, 8, 13, 21)[i], (10, 13)[b], 49730 + 10 * b + c)
    if tag == "star":
        return Boxes(i, b, c)
    if tag == "iris":
        return base.Cover((67, 87)[b], 5 + i, seed)
    return base.build(tag, i, b, c, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 1519000000 + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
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
    if tag != "assignment":
        yield from reserve47.labels(tag, obj)
        return
    yield "identity", key(tag, obj)
    assert len(set(obj.options)) == len(obj.options)
    assert set(obj.options) <= set(allocation()[1])
    for index in obj.requests:
        yield "demand", index
    yield "supply", frozenset(obj.options)
    for n in range(16):
        word = [5 if int(x) else -5 for x in format(n, "04b")]
        assert obj.decode(word * len(obj.requests)) == list(obj.options[n::16])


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
    assert sum(h[0] == "identity" for h in construction) == prior == 3150 + 480 + 360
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
    assert n == 2 * sum(SIZES.values()) == 104
    assert sum(h[0] == "identity" for h in construction) == prior + 5 * n
    assert sum(h[0] == "demand" for h in construction) == 290
    return dict(previous=prior, groups=n, targets=4 * n, digest=digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
