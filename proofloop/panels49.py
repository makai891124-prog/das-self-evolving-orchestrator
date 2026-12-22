"""Construction-only audits for two prospective v49 samples. No evaluator calls."""

from functools import lru_cache
from hashlib import sha256
import json
from random import Random

import ioh
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import minimum_spanning_tree
from sklearn.datasets import load_breast_cancer

from . import panels47 as base, reserve47, panels48, reserve48

SIZES = dict.fromkeys([*panels48.SIZES, "mst"], 4)
unused = base.unused
START = (1747000000, 1861000000)
DIM = (8, 11)


class Upgrade(base.Cut42):
    """Purchase discounts on a connected network, paying each selected fee."""

    def __init__(self, i, b, seed):
        rng = Random(seed)
        self.nodes = 18 + 2 * i + 4 * b
        vertices = list(range(self.nodes))
        rng.shuffle(vertices)
        cycle = {tuple(sorted((v, vertices[j - 1]))) for j, v in enumerate(vertices)}
        pool = [
            (u, v) for v in range(self.nodes) for u in range(v) if (u, v) not in cycle
        ]
        edges = sorted(cycle.union(rng.sample(pool, 3 * self.nodes // 2)))
        self.edges = [
            (u, v, rng.randint(13, 22), rng.randint(1, 8), rng.randint(1, 4))
            for u, v in edges
        ]
        self.d = len(edges)
        self.order = list(range(self.d))
        rng.shuffle(self.order)
        row, col, initial, upgraded, price = zip(*self.edges)
        self.graph = csr_matrix(
            (np.asarray(initial, dtype=np.int32), (row, col)),
            shape=(self.nodes, self.nodes),
        )
        self.upgraded = np.asarray(upgraded, dtype=np.int32)
        self.price = np.asarray(price, dtype=np.int32)
        assert self.graph.nnz == self.d == 5 * self.nodes // 2
        assert tuple(self.graph.indices) == col and tuple(self.graph.data) == initial
        self.reset()

    def buy(self, q):
        assert len(q) == self.d
        self.n += 1
        active = np.asarray(q) >= 0
        chosen = active[self.order]
        weighted = self.graph.copy()
        weighted.data[chosen] = self.upgraded[chosen]
        tree = minimum_spanning_tree(weighted)
        assert tree.nnz == self.nodes - 1
        return (
            int(tree.sum()) + int(self.price[chosen].sum()),
            np.where(active, 5, -5).tolist(),
        )

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (22 * (self.nodes - 1) + 4 * self.d)


@lru_cache(None)
def vectors():
    # Numerical covariates only. Integer quantization avoids floating half ties.
    raw = load_breast_cancer().data
    tmp = raw * 10**10
    assert np.max(np.abs(tmp - np.rint(tmp))) < 0.01
    fixed = np.rint(tmp).astype(np.int64)
    span = np.ptp(fixed, axis=0)
    assert np.all(span > 0) and 2001 * int(span.max()) < 2**63
    points = (2000 * (fixed - fixed.min(axis=0)) + span) // (2 * span)
    assert points.shape == (569, 30) and len(np.unique(points, axis=0)) == 569
    points.flags.writeable = False
    return points


@lru_cache(None)
def allocation():
    pool = list(range(len(vectors())))
    Random(490131).shuffle(pool)
    needs = {}
    sizes = (((5, 6, 6, 7), (6, 6, 7, 7)), ((5, 6, 6), (6, 7, 7)))
    for repeat, pair in enumerate(sizes):
        for b, config in enumerate(pair):
            for i, n in enumerate(config):
                for c in range(5):
                    needs[repeat, b, i, c] = tuple(pool.pop() for _ in range(n))
    assert len(pool) == 134
    return needs, tuple(pool)


class Assignment(panels48.Assignment):
    source49 = True

    def __init__(self, i, b, c, seed, repeat):
        needs, pool = allocation()
        self.requests = needs[repeat, b, i, c]
        self.d = self.width * len(self.requests)
        self.options = tuple(Random(seed).sample(pool, 16 * len(self.requests)))
        self.reset()

    def buy(self, q):
        self.n += 1
        requested = vectors()[list(self.requests)]
        offered = vectors()[self.decode(q)]
        costs = np.abs(requested[:, None, :] - offered[None, :, :]).sum(axis=2)
        row, col = linear_sum_assignment(costs)
        return int(costs[row, col].sum()), [5 if x >= 0 else -5 for x in q]

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (30000 * len(self.requests))


class Boxes(base.Star):
    def __init__(self, slot, b, c, repeat):
        self.width = 4 + 2 * b
        self.d = (12 + slot) * self.width
        self.size = (1 << self.width) - 1
        instance = 141900 + 13000 * repeat + (4 * b + slot) * 600 + c * 100
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            instance, 12 + slot, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0) and np.all(
            self.problem.bounds.ub == self.size
        )


def _build(tag, i, b, c, seed, repeat):
    slot = i + b * repeat
    if tag == "assignment":
        return Assignment(i, b, c, seed, repeat)
    if tag == "mst":
        return Upgrade(slot, b, seed)
    if tag == "bbob":
        return base.RT.Black(
            (3, 9, 14, 22)[slot], DIM[b], 55930 + 2200 * repeat + 10 * b + c
        )
    if tag == "bits":
        return base.Shifted((3, 6, 13, 17)[slot], (72, 102)[b], seed)
    if tag == "star":
        return Boxes(slot, b, c, repeat)
    if tag == "iris":
        return base.Cover((69, 89)[b], 5 + slot, seed)
    return base.build(tag, slot, b, c, seed)


def build(tag, i, b, c, seed):
    return _build(tag, i, b, c, seed, 0)


def fresh(tag, b, off, flip):
    yield from _fresh(tag, b, off, flip, 0)


def _fresh(tag, b, off, flip, repeat):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag] - repeat):
        s = START[repeat] + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [_build(tag, i, b, c, s + 10000 + c, repeat) for c in range(5)]
        if flip:
            group = [base.Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = DIM[b] if tag == "bbob" else obj.d
            design = base.v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def identity(tag, obj):
    if tag == "mst":
        return obj.edges, obj.order
    if tag == "assignment" and getattr(obj, "source49", False):
        source = sha256(vectors().astype("<i8").tobytes()).hexdigest()
        return obj.requests, obj.options, source
    return panels48.identity(tag, obj)


def key(tag, obj):
    return json.dumps([tag, identity(tag, obj)], separators=(",", ":"))


def labels(tag, obj):
    if tag == "mst":
        yield "identity", key(tag, obj)
        yield "network49", tuple(obj.edges)
        yield "topology49", tuple((u, v) for u, v, _, _, _ in obj.edges)
        assert sorted(obj.order) == list(range(obj.d))
        seen = {0}
        for _ in range(obj.nodes):
            before = len(seen)
            for u, v, old, new, cost in obj.edges:
                assert 0 <= u < v < obj.nodes and 0 < new < old and cost > 0
                if u in seen or v in seen:
                    seen.update((u, v))
            if len(seen) == before:
                break
        assert len(seen) == obj.nodes
    elif tag == "assignment" and getattr(obj, "source49", False):
        yield "identity", key(tag, obj)
        assert len(set(obj.options)) == len(obj.options)
        assert set(obj.options) <= set(allocation()[1])
        assert not set(obj.requests).intersection(allocation()[1])
        for index in obj.requests:
            yield "demand49", index
        yield "supply49", frozenset(obj.options)
        for n in range(16):
            word = [5 if int(x) else -5 for x in format(n, "04b")]
            assert obj.decode(word * len(obj.requests)) == list(obj.options[n::16])
    else:
        yield from reserve48.labels(tag, obj)


def _audit(repeat):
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
        panels48,
        reserve48,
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
    assert sum(h[0] == "identity" for h in construction) == prior == 4900
    if repeat:
        first = check_new(0, construction, roots, prior)
        prior += first["groups"] * 5
    return check_new(repeat, construction, roots, prior)


def check_new(repeat, construction, roots, prior):
    old_groups = len(roots)
    digest = sha256()
    for tag in SIZES:
        for b in (0, 1):
            variants = [
                _fresh(tag, b, off, flip, repeat)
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
    assert n == 2 * len(SIZES) * (4 - repeat)
    assert sum(h[0] == "identity" for h in construction) == prior + 5 * n
    assert sum(h[0] == "demand49" for h in construction) == (250, 435)[repeat]
    assert sum(h[0] == "network49" for h in construction) == (40, 70)[repeat]
    return dict(previous=prior, groups=n, targets=4 * n, digest=digest.hexdigest())


def audit():
    return _audit(0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
