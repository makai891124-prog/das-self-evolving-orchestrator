"""Two preassigned panels. Only construction identities are inspected by the audit."""

from hashlib import sha256
import json
from random import Random

import ioh
import networkx as nx
import numpy as np
from sklearn.datasets import make_biclusters, make_regression

from .follow42 import Shifted
from .panels42 import (
    Cover,
    Cut42,
    Glyph,
    Independent,
    Matching42,
    Mirror,
    RT,
    Regression42,
    v34,
)
from .panels43 import identity as prior_identity

SIZES = dict(
    bits=8,
    bbob=8,
    cuts=6,
    iris=4,
    independent=4,
    matching=4,
    regression=4,
    wmodel=6,
    star=6,
    bicluster=6,
)
PBO = (4, 5, 8, 9, 11, 12, 15, 16)
BBOB = (2, 4, 7, 9, 11, 13, 16, 20)


class WModel(Shifted):
    """IOH W-model with an instance-specific change of binary coordinates."""

    def __init__(self, i, b, seed):
        self.d = (72, 96)[b]
        self.neutral, self.block = ((2, 2), (3, 4), (4, 3))[i // 2]
        assert self.d % (self.neutral * self.block) == 0
        family = (ioh.problem.WModelOneMax, ioh.problem.WModelLeadingOnes)[i % 2]
        self.problem = family(1, self.d, 0.0, self.block, self.neutral, 0)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(self.d))


class Star(RT.Bits):
    """Bijective big-endian bit encoding of all the bounded integer grid indices."""

    def __init__(self, i, b, c):
        self.width = 5 + b
        self.d = self.width * (7 + i)
        self.size = (1 << self.width) - 1
        instance = 4500 + (7 * b + i) * 512 + 80 * c
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            instance, 7 + i, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0)
        assert np.all(self.problem.bounds.ub == self.size)

    def decode(self, q):
        assert len(q) == self.d
        w = self.width
        return [
            sum(int(v >= 0) << (w - j - 1) for j, v in enumerate(q[t : t + w]))
            for t in range(0, self.d, w)
        ]

    def buy(self, q):
        return -self.problem(self.decode(q)), [5 if x >= 0 else -5 for x in q]


class Block(Glyph):
    """Select rows and columns to maximize the resulting rectangular weight sum."""

    def __init__(self, i, b, seed):
        self.rows = 20 + i + 7 * b
        self.d = (49, 67)[b]
        x, _, _ = make_biclusters(
            shape=(self.rows, self.d - self.rows),
            n_clusters=3 + i % 3,
            noise=4 + b,
            minval=35,
            maxval=85,
            random_state=seed,
        )
        self.matrix = np.rint(100 * (x - 25)).astype(np.int64)
        self.reset()

    def buy(self, q):
        self.n += 1
        z = (np.asarray(q) >= 0).astype(np.int64)
        return (
            -int(z[: self.rows] @ self.matrix @ z[self.rows :]),
            (10 * z - 5).tolist(),
        )

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (100 * self.matrix.size)


class Pairs(Matching42):
    def __init__(self, i, b, seed):
        self.d = (53, 73)[b]
        n = 12 + i + 3 * b
        g = nx.bipartite.gnmk_random_graph(n, n + 4, self.d, seed=seed)
        self.edges = sorted(g.edges)
        assert len(self.edges) == self.d
        self.reset()


class Signal(Regression42):
    def __init__(self, i, b, seed):
        self.d = (55, 69)[b]
        x, y = make_regression(
            n_samples=45 + 3 * i,
            n_features=self.d,
            n_informative=5 + i,
            noise=3.0 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted(PBO[i], (51, 83)[b], seed)
    if tag == "bbob":
        return RT.Black(BBOB[i], (21, 22)[b], 20460 + 10 * b + c)
    if tag == "iris":
        return Cover((58, 74)[b], 4 + i, seed)
    if tag == "independent":
        return Independent(30 + 8 * b + 2 * i, seed, i)
    if tag == "cuts":
        n = 33 + 2 * i + 12 * b
        graphs = [
            lambda: nx.gnp_random_graph(n, 0.23, seed=seed),
            lambda: nx.random_regular_graph(6, n, seed=seed),
            lambda: nx.newman_watts_strogatz_graph(n, 4, 0.28, seed=seed),
            lambda: nx.powerlaw_cluster_graph(n, 2, 0.32, seed=seed),
            lambda: nx.random_geometric_graph(n, 0.32, seed=seed),
            lambda: nx.gnm_random_graph(n, 3 * n, seed=seed),
        ]
        return Cut42(graphs[i]())
    if tag == "star":
        return Star(i, b, c)
    return {
        "matching": Pairs,
        "regression": Signal,
        "bicluster": Block,
        "wmodel": WModel,
    }[tag](i, b, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 629000000 + 10000000 * b + 1000000 * list(SIZES).index(tag) + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(obj, True) for obj in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (21, 22)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in series] for series in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def identity(tag, obj):
    if tag == "bits":
        return obj.problem.meta_data.problem_id, min(
            obj.mask, tuple(-v for v in obj.mask)
        )
    if tag == "wmodel":
        return (
            obj.problem.meta_data.name,
            obj.block,
            obj.neutral,
            min(obj.mask, tuple(-v for v in obj.mask)),
        )
    if tag == "star":
        return obj.width, obj.problem.grid.tolist()
    if tag == "bicluster":
        return obj.matrix.tolist()
    return prior_identity(tag, obj)


def audit():
    keys = set()
    roots = []
    grids = set()
    digest = sha256()
    for tag in SIZES:
        for b in (0, 1):
            for i, task, s in fresh(tag, b, False, False):
                roots.append(s)
                for c in range(5):
                    row = task(c, 0 if c == 0 else 10 + c)
                    assert row[:3] == (tag, str(i), False)
                    obj = row[3]
                    key = json.dumps([tag, identity(tag, obj)], separators=(",", ":"))
                    assert key not in keys
                    keys.add(key)
                    digest.update((key + "\n").encode())
                    if tag == "star":
                        for point in obj.problem.grid:
                            assert tuple(point) not in grids
                            grids.add(tuple(point))
                        for n in range(obj.size + 1):
                            word = [
                                5 if int(x) else -5 for x in format(n, f"0{obj.width}b")
                            ]
                            assert obj.decode(word * (i + 7)) == [n] * (i + 7)
                    if tag in ("bits", "star", "bbob", "wmodel"):
                        assert obj.problem.state.evaluations == 0
                        if tag != "bbob":
                            assert (
                                obj.problem.meta_data.optimization_type
                                == ioh.OptimizationType.MAX
                            )
                    else:
                        assert obj.n == 0
    roots.sort()
    assert min(y - x for x, y in zip(roots, roots[1:])) >= 30000
    assert len(keys) == 10 * sum(SIZES.values())
    return dict(
        groups=len(roots),
        targets=4 * len(roots),
        grid_points=len(grids),
        digest=digest.hexdigest(),
    )


if __name__ == "__main__":
    print(audit())
