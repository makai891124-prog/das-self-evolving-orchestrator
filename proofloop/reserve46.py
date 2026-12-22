"""Additional held-out v46 panels, with construction-level disjointness checks."""

from hashlib import sha256
from random import Random

import ioh
import networkx as nx
import numpy as np
from sklearn.datasets import make_biclusters, make_regression

from . import panels43, panels44, reserve44, panels45, reserve45, panels46
from .panels45 import (
    Block,
    Cover,
    Cut42,
    Mirror,
    RT,
    Restricted,
    Shifted,
    Signal,
    Star,
    WModel,
    limits,
    v34,
)

SIZES = dict.fromkeys(panels46.SIZES, 3)


class Unequal(panels46.Communities):
    """Vary planted block sizes while retaining the exact anchor and scoring rule."""

    def __init__(self, i, b, seed):
        k = 6 + i + 4 * b
        sizes = (k, k + 1, k + 3, k + 4)
        self.graph = nx.random_partition_graph(sizes, 0.41, 0.03 + 0.025 * i, seed=seed)
        rng = Random(seed + 1700)
        self.anchors = tuple(
            sum(sizes[:j]) + rng.randrange(s) for j, s in enumerate(sizes)
        )
        self.order = [u for u in sorted(self.graph) if u not in self.anchors]
        rng.shuffle(self.order)
        self.d = 2 * len(self.order)
        self.scale = (2 * self.graph.number_of_edges()) ** 2
        assert self.scale > 0
        self.reset()


class Menu(Restricted):
    def __init__(self, tag, i, b, seed):
        self.fid = 2100 + i if tag == "coverage" else 2301 + b
        self.problem = ioh.get_problem(self.fid, problem_class=ioh.ProblemClass.GRAPH)
        self.nvar = self.problem.meta_data.n_variables
        if tag == "coverage":
            self.width = 5
            self.groups = 7 + b
            assert (
                max(self.problem.graph.constraint_weights) * self.groups
                <= self.problem.graph.meta.constraint_limit
            )
        else:
            self.width = 4
            self.groups = 15 + 3 * b + i
            n, maxw, cap = limits(self.fid)
            assert n == self.nvar and self.groups * maxw <= cap
        self.d = self.width * self.groups
        self.support = Random(seed).sample(
            range(self.nvar), self.groups * (1 << self.width)
        )


class Interaction(WModel):
    def __init__(self, i, b, seed):
        self.d = (54, 108)[b]
        self.neutral, self.block = ((3, 3), (6, 3))[i // 2]
        assert self.d % (self.neutral * self.block) == 0
        family = (ioh.problem.WModelOneMax, ioh.problem.WModelLeadingOnes)[i % 2]
        self.problem = family(1, self.d, 0.0, self.block, self.neutral, 0)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(self.d))


class Boxes(Star):
    def __init__(self, i, b, c):
        self.width = 5 + 2 * b
        self.d = (9 + i) * self.width
        self.size = (1 << self.width) - 1
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            73500 + (3 * b + i) * 800 + c * 150, 9 + i, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0) and np.all(
            self.problem.bounds.ub == self.size
        )


class Rectangle(Block):
    def __init__(self, i, b, seed):
        self.rows = 20 + i + 5 * b
        self.d = (48, 66)[b]
        a, _, _ = make_biclusters(
            shape=(self.rows, self.d - self.rows),
            n_clusters=4 + i,
            noise=4.2 + b,
            minval=37,
            maxval=84,
            random_state=seed,
        )
        self.matrix = np.rint(100 * (a - 25)).astype(np.int64)
        self.reset()


class Variables(Signal):
    def __init__(self, i, b, seed):
        self.d = (49, 65)[b]
        x, y = make_regression(
            n_samples=58 + 3 * i,
            n_features=self.d,
            n_informative=8 + i,
            noise=3.2 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted((5, 10, 13)[i], (63, 93)[b], seed)
    if tag == "bbob":
        return RT.Black((6, 14, 19)[i], (7, 11)[b], 40820 + 10 * b + c)
    if tag == "star":
        return Boxes(i, b, c)
    if tag in ("packing", "coverage"):
        return Menu(tag, i, b, seed)
    if tag == "iris":
        return Cover((65, 85)[b], 4 + i, seed)
    if tag == "cuts":
        n = 72 + 6 * b + 2 * i
        generators = [
            lambda: nx.fast_gnp_random_graph(n, 0.16, seed=seed),
            lambda: nx.newman_watts_strogatz_graph(n, 6, 0.38, seed=seed),
            lambda: nx.barabasi_albert_graph(n, 4, seed=seed),
        ]
        return Cut42(generators[i]())
    return {
        "communities": Unequal,
        "wmodel": Interaction,
        "bicluster": Rectangle,
        "regression": Variables,
    }[tag](i, b, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 1175000000 + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (7, 11)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def identity(tag, obj):
    return panels46.identity(tag, obj)


key = panels46.key
unused = panels46.unused


def audit():
    # Only constructors and their metadata. Never request scores.
    keys, points, menus, networks = set(), set(), set(), set()
    for panel, base in [
        (panels43, 513000000),
        (panels44, 629000000),
        (reserve44, 735000000),
        (panels45, 887000000),
        (reserve45, 942000000),
        (panels46, 1053000000),
    ]:
        for tag in panel.SIZES:
            for b in (0, 1):
                for i in range(panel.SIZES[tag]):
                    seed = (
                        base
                        + b * (20000000 if panel is panels46 else 10000000)
                        + list(panel.SIZES).index(tag) * 1000000
                        + i * 30000
                    )
                    for c in range(5):
                        obj = panel.build(tag, i, b, c, seed + 10000 + c)
                        keys.add(key(tag, obj))
                        if tag == "communities":
                            networks.add(tuple(sorted(obj.graph.edges)))
                        if tag == "star":
                            points.update(map(tuple, obj.problem.grid))
                        if tag in ("packing", "coverage"):
                            menus.add((obj.fid, frozenset(obj.support)))
                        unused(obj)
    previous = len(keys)
    roots = []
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
                assert len({(i, s) for i, t, s in group}) == 1
                roots.append(group[0][2])
                for c in range(5):
                    rows = [t(c, 0 if c == 0 else c + 10) for i, t, s in group]
                    obj = rows[0][3]
                    h = key(tag, obj)
                    assert h not in keys
                    keys.add(h)
                    digest.update((h + "\n").encode())
                    for row in rows:
                        assert key(tag, row[3]) == h
                        unused(row[3])
                    x, y = rows[0][4], rows[1][4]
                    assert x[:2] == y[:2] and x[2] != y[2]
                    if tag != "bbob":
                        for orig, rev in zip(rows[:2], rows[2:], strict=True):
                            assert all(
                                np.array_equal(x, -np.asarray(y))
                                for x, y in zip(orig[4], rev[4], strict=True)
                            )
                    if tag == "star":
                        for point in obj.problem.grid:
                            assert tuple(point) not in points
                            points.add(tuple(point))
                    if tag in ("packing", "coverage"):
                        m = (obj.fid, frozenset(obj.support))
                        assert m not in menus
                        menus.add(m)
                    if tag == "communities":
                        network = tuple(sorted(obj.graph.edges))
                        assert network not in networks
                        networks.add(network)
                        for n in range(4):
                            pair = [5 if n & 2 else -5, 5 if n & 1 else -5]
                            partition = obj.partition(pair * len(obj.order))
                            assert partition[n] == set(obj.order) | {obj.anchors[n]}
                            assert set.union(*partition) == set(obj.graph)
                            assert sum(map(len, partition)) == len(obj.graph)
                        unused(obj)
                    if tag in ("packing", "coverage", "star"):
                        for n in range(1 << obj.width):
                            word = [
                                5 if int(x) else -5 for x in format(n, f"0{obj.width}b")
                            ]
                            arity = obj.d // obj.width
                            vector = obj.decode(word * arity)
                            if tag == "star":
                                assert vector == [n] * arity
                            else:
                                assert sum(vector) == arity
                                assert all(
                                    vector[j] for j in obj.support[n :: 1 << obj.width]
                                )
    roots.sort()
    assert min(y - x for x, y in zip(roots, roots[1:])) >= 30000
    assert len(keys) - previous == 10 * sum(SIZES.values())
    return dict(
        previous=previous,
        groups=len(roots),
        targets=4 * len(roots),
        digest=digest.hexdigest(),
    )


if __name__ == "__main__":
    print(audit())
