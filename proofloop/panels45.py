"""Disjoint v45 panels. Two restricted native IOH objectives, no outcome-based filtering."""

from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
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
    identity as older,
    v34,
)

SIZES = dict(
    bits=6,
    bbob=6,
    cuts=6,
    iris=4,
    regression=4,
    wmodel=6,
    star=6,
    bicluster=4,
    coverage=4,
    packing=4,
)


@lru_cache(None)
def limits(fid):
    root = Path(ioh.__file__).resolve().parent / "static"
    file = (
        (root / "example_list_pwt").read_text(encoding="utf8").splitlines()[fid - 2300]
    )
    data = (root / file.strip()).read_text(encoding="utf8").splitlines()
    capacity = next(
        int(x.split(":")[1]) for x in data if x.startswith("CAPACITY OF KNAPSACK")
    )
    start = next(i for i, x in enumerate(data) if x.startswith("ITEMS SECTION"))
    weights = [int(x.split()[2]) for x in data[start + 1 :] if x.strip()]
    return len(weights), max(weights), capacity


class Restricted(RT.Bits):
    """One native choice per group. All other native coordinates are zero."""

    def __init__(self, tag, i, b, seed):
        self.fid = 2100 + i if tag == "coverage" else 2301 + b
        self.problem = ioh.get_problem(self.fid, problem_class=ioh.ProblemClass.GRAPH)
        self.nvar = self.problem.meta_data.n_variables
        if tag == "coverage":
            self.width = 3 + b
            self.groups = 10
            assert (
                max(self.problem.graph.constraint_weights) * self.groups
                <= self.problem.graph.meta.constraint_limit
            )
        else:
            self.width = 2
            self.groups = 19 + 5 * b + 2 * i
            n, maxw, cap = limits(self.fid)
            assert n == self.nvar and self.groups * maxw <= cap
        self.d = self.width * self.groups
        self.support = Random(seed).sample(
            range(self.nvar), self.groups * (1 << self.width)
        )

    def decode(self, q):
        assert len(q) == self.d
        z = [0] * self.nvar
        w = self.width
        for k in range(self.groups):
            code = sum(int(q[k * w + j] >= 0) << (w - j - 1) for j in range(w))
            z[self.support[(k << w) + code]] = 1
        return z

    def buy(self, q):
        return -self.problem(self.decode(q)), [5 if v >= 0 else -5 for v in q]


class Interactions(WModel):
    def __init__(self, i, b, seed):
        self.d = (48, 120)[b]
        self.neutral, self.block = ((2, 4), (4, 2), (2, 6))[i // 2]
        assert self.d % (self.neutral * self.block) == 0
        family = (ioh.problem.WModelOneMax, ioh.problem.WModelLeadingOnes)[i % 2]
        self.problem = family(1, self.d, 0.0, self.block, self.neutral, 0)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(self.d))


class Boxes(Star):
    def __init__(self, i, b, c):
        self.width = 6 + b
        self.d = (4 + i) * self.width
        self.size = (1 << self.width) - 1
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            24500 + (6 * b + i) * 800 + c * 150, 4 + i, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0) and np.all(
            self.problem.bounds.ub == self.size
        )


class Rectangle(Block):
    def __init__(self, i, b, seed):
        self.rows = 21 + i + b * 8
        self.d = (51, 75)[b]
        a, _, _ = make_biclusters(
            shape=(self.rows, self.d - self.rows),
            n_clusters=3 + i,
            noise=5 + b,
            minval=38,
            maxval=90,
            random_state=seed,
        )
        self.matrix = np.rint(100 * (a - 25)).astype(np.int64)
        self.reset()


class Support(Signal):
    def __init__(self, i, b, seed):
        self.d = (56, 64)[b]
        x, y = make_regression(
            n_samples=51 + 3 * i,
            n_features=self.d,
            n_informative=7 + i,
            noise=3.5 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted(18 + i, (64, 100)[b], seed)
    if tag == "bbob":
        return RT.Black((1, 5, 8, 12, 17, 21)[i], (4, 8)[b], 30170 + 10 * b + c)
    if tag == "star":
        return Boxes(i, b, c)
    if tag in ("coverage", "packing"):
        return Restricted(tag, i, b, seed)
    if tag == "iris":
        return Cover((55, 77)[b], 5 + i, seed)
    if tag == "cuts":
        n = 48 + 12 * b + 2 * i
        generators = [
            lambda: nx.gnp_random_graph(n, 0.19, seed=seed),
            lambda: nx.random_regular_graph(5, n, seed=seed),
            lambda: nx.barabasi_albert_graph(n, 4, seed=seed),
            lambda: nx.connected_watts_strogatz_graph(n, 8, 0.27, seed=seed),
            lambda: nx.random_geometric_graph(n, 0.23, seed=seed),
            lambda: nx.powerlaw_cluster_graph(n, 3, 0.35, seed=seed),
        ]
        return Cut42(generators[i]())
    return {"wmodel": Interactions, "regression": Support, "bicluster": Rectangle}[tag](
        i, b, seed
    )


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 887000000 + b * 10000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (4, 8)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def identity(tag, obj):
    if tag in ("packing", "coverage"):
        return obj.fid, obj.nvar, obj.width, obj.support
    return older(tag, obj)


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
                            if tag != "bbob":
                                assert (
                                    a.problem.meta_data.optimization_type
                                    == ioh.OptimizationType.MAX
                                )
                        else:
                            assert a.n == 0
                    first, second = rows[0][4], rows[1][4]
                    assert first[:2] == second[:2] and first[2] != second[2]
                    if tag != "bbob":
                        for orig, rev in zip(rows[:2], rows[2:], strict=True):
                            assert all(
                                np.array_equal(a, -np.asarray(b2))
                                for a, b2 in zip(orig[4], rev[4], strict=True)
                            )
                    key = json.dumps([tag, h], separators=(",", ":"))
                    assert key not in keys
                    keys.add(key)
                    digest.update((key + "\n").encode())
                    if tag == "star":
                        for p in obj.problem.grid:
                            assert tuple(p) not in grids
                            grids.add(tuple(p))
                    if tag in ("coverage", "packing", "star"):
                        for n in range(1 << obj.width):
                            word = [
                                5 if int(x) else -5 for x in format(n, f"0{obj.width}b")
                            ]
                            vec = obj.decode(word * (obj.d // obj.width))
                            if tag == "star":
                                assert vec == [n] * (i + 4)
                            else:
                                assert sum(vec) == obj.groups
                                assert all(
                                    vec[j] for j in obj.support[n :: 1 << obj.width]
                                )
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
