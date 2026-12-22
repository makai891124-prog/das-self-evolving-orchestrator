"""Smaller prospective follow-up, using the exact v44 query interfaces."""

from hashlib import sha256
import json
from random import Random
import ioh
import networkx as nx
import numpy as np
from sklearn.datasets import make_biclusters, make_regression

from .panels44 import (
    Block,
    Cover,
    Cut42,
    Mirror,
    RT,
    Shifted,
    Signal,
    Star,
    WModel,
    identity,
    v34,
)

SIZES = dict(
    bits=4, bbob=4, cuts=4, iris=4, regression=4, wmodel=4, star=4, bicluster=4
)


class Interactions(WModel):
    def __init__(self, i, b, seed):
        self.d = (60, 90)[b]
        self.neutral, self.block = ((3, 2), (2, 3))[i // 2]
        assert self.d % (self.neutral * self.block) == 0
        family = (ioh.problem.WModelOneMax, ioh.problem.WModelLeadingOnes)[i % 2]
        self.problem = family(1, self.d, 0.0, self.block, self.neutral, 0)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(self.d))


class Boxes(Star):
    def __init__(self, i, b, c):
        self.width = 4 + b
        self.d = self.width * (13 + i)
        self.size = (1 << self.width) - 1
        instance = 12800 + (4 * b + i) * 256 + 40 * c
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            instance, 13 + i, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0)
        assert np.all(self.problem.bounds.ub == self.size)


class Rectangle(Block):
    def __init__(self, i, b, seed):
        self.rows = 22 + i + b * 5
        self.d = (54, 72)[b]
        matrix, _, _ = make_biclusters(
            shape=(self.rows, self.d - self.rows),
            n_clusters=3 + i,
            noise=6 + b,
            minval=40,
            maxval=80,
            random_state=seed,
        )
        self.matrix = np.rint(100 * (matrix - 25)).astype(np.int64)
        self.reset()


class Support(Signal):
    def __init__(self, i, b, seed):
        self.d = (47, 63)[b]
        x, y = make_regression(
            n_samples=54 + 2 * i,
            n_features=self.d,
            n_informative=6 + i,
            noise=2.5 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted((1, 2, 18, 19)[i], (57, 89)[b], seed)
    if tag == "bbob":
        return RT.Black((18, 19, 22, 23)[i], (23, 24)[b], 22360 + 10 * b + c)
    if tag == "star":
        return Boxes(i, b, c)
    if tag == "iris":
        return Cover((52, 70)[b], 6 + i, seed)
    if tag == "cuts":
        n = 62 + 8 * b + 2 * i
        factories = [
            lambda: nx.random_regular_graph(5, n, seed=seed),
            lambda: nx.fast_gnp_random_graph(n, 0.16, seed=seed),
            lambda: nx.barabasi_albert_graph(n, 3, seed=seed),
            lambda: nx.connected_watts_strogatz_graph(n, 6, 0.4, seed=seed),
        ]
        return Cut42(factories[i]())
    return {"bicluster": Rectangle, "regression": Support, "wmodel": Interactions}[tag](
        i, b, seed
    )


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 735000000 + b * 10000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (23, 24)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def audit():
    keys, grids, roots = set(), set(), []
    digest = sha256()
    for tag in SIZES:
        for b in (0, 1):
            controls = [
                fresh(tag, b, off, flip)
                for flip in (False, True)
                for off in (False, True)
                if tag != "bbob" or not flip
            ]
            for group in zip(*controls, strict=True):
                assert len({(i, s) for i, t, s in group}) == 1
                i, _, s = group[0]
                roots.append(s)
                for c in range(5):
                    rows = [t(c, 0 if c == 0 else c + 10) for _, t, _ in group]
                    obj = rows[0][3]
                    h = identity(tag, obj)
                    for row in rows:
                        a = row[3]
                        assert identity(tag, a) == h
                        if hasattr(a, "problem"):
                            assert a.problem.state.evaluations == 0
                        else:
                            assert a.n == 0
                    first, second = rows[0][4], rows[1][4]
                    assert first[:2] == second[:2] and first[2] != second[2]
                    if tag != "bbob":
                        for orig, reverse in zip(rows[:2], rows[2:], strict=True):
                            assert all(
                                np.array_equal(x, -np.asarray(y))
                                for x, y in zip(orig[4], reverse[4], strict=True)
                            )
                    key = json.dumps([tag, h], separators=(",", ":"))
                    assert key not in keys
                    keys.add(key)
                    digest.update((key + "\n").encode())
                    if tag == "star":
                        for p in obj.problem.grid:
                            assert tuple(p) not in grids
                            grids.add(tuple(p))
                        for n in range(obj.size + 1):
                            word = [
                                5 if int(x) else -5 for x in format(n, f"0{obj.width}b")
                            ]
                            assert obj.decode(word * (i + 13)) == [n] * (i + 13)
    roots.sort()
    assert min(y - x for x, y in zip(roots, roots[1:])) >= 30000
    assert len(keys) == 10 * sum(SIZES.values())
    return dict(
        groups=len(roots),
        targets=len(roots) * 4,
        grid_points=len(grids),
        digest=digest.hexdigest(),
    )


if __name__ == "__main__":
    print(audit())
