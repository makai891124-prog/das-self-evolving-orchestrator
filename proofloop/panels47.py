"""Independent v47 panels, with construction-level disjointness checks."""

from hashlib import sha256
from random import Random
import json
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

import ioh
import networkx as nx
import numpy as np
from sklearn.datasets import make_biclusters, make_regression

from . import panels43, panels44, reserve44, panels45, reserve45, panels46, reserve46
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

SIZES = dict.fromkeys([*reserve46.SIZES, "maxflow"], 4)


class Expansion(Cut42):
    """Maximize integer throughput. At equal flow pay for each upgraded arc."""

    def __init__(self, i, b, seed):
        rng = Random(seed)
        width = 5 + i + 2 * b
        self.nodes = 3 * width + 2
        layers = [list(range(1 + j * width, 1 + (j + 1) * width)) for j in range(3)]
        specs = []
        for v in layers[0]:
            specs.append((0, v, rng.randint(2, 5), rng.randint(3, 8)))
        for left, right in zip(layers, layers[1:]):
            rng.shuffle(left)
            rng.shuffle(right)
            for k, u in enumerate(left):
                for offset in range(3):
                    v = right[(k + offset) % width]
                    specs.append((u, v, rng.randint(1, 2), rng.randint(1, 4)))
        for u in layers[-1]:
            specs.append((u, self.nodes - 1, rng.randint(2, 5), rng.randint(3, 8)))
        self.edges = sorted(specs)
        self.d = len(specs)
        self.order = list(range(self.d))
        rng.shuffle(self.order)
        rows, cols, capacity, price = zip(*self.edges)
        self.core = csr_matrix(
            (np.asarray(capacity, dtype=np.int32), (rows, cols)),
            shape=(self.nodes, self.nodes),
        )
        self.extra = np.asarray(price, dtype=np.int32)
        assert self.d == self.core.nnz == 8 * width
        assert tuple(self.core.data) == capacity and tuple(self.core.indices) == cols
        self.reset()

    def buy(self, q):
        self.n += 1
        activated = (np.asarray(q) >= 0).astype(np.int32)
        graph = self.core.copy()
        graph.data += self.extra * activated[self.order]
        flow = maximum_flow(graph, 0, self.nodes - 1, method="dinic").flow_value
        return (
            int(activated.sum()) - (self.d + 1) * int(flow),
            (10 * activated - 5).tolist(),
        )

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (self.d + 1)


class Unequal(panels46.Communities):
    """Vary planted block sizes while retaining the exact anchor and scoring rule."""

    def __init__(self, i, b, seed):
        k = 5 + i + 5 * b
        sizes = (k, k + 2, k + 3, k + 6)
        self.graph = nx.random_partition_graph(sizes, 0.47, 0.04 + 0.02 * i, seed=seed)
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
            self.width = 4 + b
            self.groups = 6 + i
            assert (
                max(self.problem.graph.constraint_weights) * self.groups
                <= self.problem.graph.meta.constraint_limit
            )
        else:
            self.width = 3
            self.groups = 17 + 4 * b + i
            n, maxw, cap = limits(self.fid)
            assert n == self.nvar and self.groups * maxw <= cap
        self.d = self.width * self.groups
        self.support = Random(seed).sample(
            range(self.nvar), self.groups * (1 << self.width)
        )


class Interaction(WModel):
    def __init__(self, i, b, seed):
        self.d = (60, 120)[b]
        self.neutral, self.block = ((2, 10), (4, 5))[i // 2]
        assert self.d % (self.neutral * self.block) == 0
        family = (ioh.problem.WModelOneMax, ioh.problem.WModelLeadingOnes)[i % 2]
        self.problem = family(1, self.d, 0.0, self.block, self.neutral, 0)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(self.d))


class Boxes(Star):
    def __init__(self, i, b, c):
        self.width = 4 + 2 * b
        self.d = (12 + i) * self.width
        self.size = (1 << self.width) - 1
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            85700 + (4 * b + i) * 600 + c * 100, 12 + i, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0) and np.all(
            self.problem.bounds.ub == self.size
        )


class Rectangle(Block):
    def __init__(self, i, b, seed):
        self.rows = 22 + i + 6 * b
        self.d = (53, 69)[b]
        a, _, _ = make_biclusters(
            shape=(self.rows, self.d - self.rows),
            n_clusters=4 + i,
            noise=3.7 + b,
            minval=37,
            maxval=84,
            random_state=seed,
        )
        self.matrix = np.rint(100 * (a - 25)).astype(np.int64)
        self.reset()


class Variables(Signal):
    def __init__(self, i, b, seed):
        self.d = (58, 76)[b]
        x, y = make_regression(
            n_samples=65 + 2 * i,
            n_features=self.d,
            n_informative=10 + i,
            noise=2.4 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted((1, 6, 11, 16)[i], (66, 90)[b], seed)
    if tag == "bbob":
        return RT.Black((4, 10, 15, 23)[i], (9, 12)[b], 43910 + 10 * b + c)
    if tag == "star":
        return Boxes(i, b, c)
    if tag in ("packing", "coverage"):
        return Menu(tag, i, b, seed)
    if tag == "iris":
        return Cover((63, 83)[b], 5 + i, seed)
    if tag == "cuts":
        n = 54 + 8 * b + 2 * i
        generators = [
            lambda: nx.fast_gnp_random_graph(n, 0.22, seed=seed),
            lambda: nx.random_regular_graph(5, n, seed=seed),
            lambda: nx.newman_watts_strogatz_graph(n, 6, 0.3, seed=seed),
            lambda: nx.barabasi_albert_graph(n, 2, seed=seed),
        ]
        return Cut42(generators[i]())
    return {
        "communities": Unequal,
        "maxflow": Expansion,
        "wmodel": Interaction,
        "bicluster": Rectangle,
        "regression": Variables,
    }[tag](i, b, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 1283000000 + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (9, 12)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def identity(tag, obj):
    if tag == "maxflow":
        return obj.edges, obj.order
    return panels46.identity(tag, obj)


def key(tag, obj):
    return json.dumps([tag, identity(tag, obj)], separators=(",", ":"))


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
        (reserve46, 1175000000),
    ]:
        for tag in panel.SIZES:
            for b in (0, 1):
                for i in range(panel.SIZES[tag]):
                    seed = (
                        base
                        + b * (20000000 if panel in (panels46, reserve46) else 10000000)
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
                    if tag == "maxflow":
                        assert sorted(obj.order) == list(range(obj.d))
                        assert all(
                            0 <= u < v < obj.nodes and w > 0 and gain > 0
                            for u, v, w, gain in obj.edges
                        )
                        assert tuple(obj.edges) not in networks
                        networks.add(tuple(obj.edges))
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
