"""Two held-out v46 panels, with construction-level disjointness checks."""

from hashlib import sha256
import json
from random import Random

import ioh
import networkx as nx
import numpy as np
from sklearn.datasets import make_biclusters, make_regression

from . import panels43, panels44, reserve44, panels45, reserve45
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
    identity as previous_identity,
    limits,
    v34,
)

SIZES = dict.fromkeys([*reserve45.SIZES, "communities"], 4)


class Communities(Cut42):
    """Four nonempty communities with distinguished anchors. Use NetworkX scoring."""

    def __init__(self, i, b, seed):
        n = 7 + i + 4 * b
        self.graph = nx.planted_partition_graph(4, n, 0.49, 0.05 + 0.02 * i, seed=seed)
        rng = Random(seed + 1700)
        self.anchors = tuple(n * k + rng.randrange(n) for k in range(4))
        self.order = [u for u in sorted(self.graph) if u not in self.anchors]
        rng.shuffle(self.order)
        self.d = 2 * len(self.order)
        self.scale = (2 * self.graph.number_of_edges()) ** 2
        assert self.scale > 0
        self.reset()

    def partition(self, q):
        assert len(q) == self.d
        groups = [{u} for u in self.anchors]
        for j, u in enumerate(self.order):
            code = 2 * int(q[2 * j] >= 0) + int(q[2 * j + 1] >= 0)
            groups[code].add(u)
        return groups

    def buy(self, q):
        self.n += 1
        value = nx.community.modularity(
            self.graph, self.partition(q), weight=None, resolution=1
        )
        # Modularity of a simple graph is a multiple of 1 / (2m)^2.
        return -int(round(value * self.scale)), [5 if v >= 0 else -5 for v in q]

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / self.scale


def identity(tag, obj):
    if tag == "communities":
        links = sorted(sorted(e) for e in obj.graph.edges)
        return links, obj.anchors, obj.order
    return previous_identity(tag, obj)


class Menu(Restricted):
    def __init__(self, tag, i, b, seed):
        self.fid = 2100 + i if tag == "coverage" else 2301 + b
        self.problem = ioh.get_problem(self.fid, problem_class=ioh.ProblemClass.GRAPH)
        self.nvar = self.problem.meta_data.n_variables
        if tag == "coverage":
            self.width = 3 + b
            self.groups = 9
            assert (
                max(self.problem.graph.constraint_weights) * self.groups
                <= self.problem.graph.meta.constraint_limit
            )
        else:
            self.width = 3
            self.groups = 20 + 4 * b + i
            n, maxw, cap = limits(self.fid)
            assert n == self.nvar and self.groups * maxw <= cap
        self.d = self.width * self.groups
        self.support = Random(seed).sample(
            range(self.nvar), self.groups * (1 << self.width)
        )


class Interaction(WModel):
    def __init__(self, i, b, seed):
        self.d = (64, 128)[b]
        self.neutral, self.block = ((2, 8), (4, 4))[i // 2]
        assert self.d % (self.neutral * self.block) == 0
        family = (ioh.problem.WModelOneMax, ioh.problem.WModelLeadingOnes)[i % 2]
        self.problem = family(1, self.d, 0.0, self.block, self.neutral, 0)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(self.d))


class Boxes(Star):
    def __init__(self, i, b, c):
        self.width = 5 + b
        self.d = (6 + i) * self.width
        self.size = (1 << self.width) - 1
        self.problem = ioh.problem.IntegerStarDiscrepancy(
            54000 + (4 * b + i) * 600 + c * 100, 6 + i, self.size, ioh.problem.SOBOL
        )
        assert np.all(self.problem.bounds.lb == 0) and np.all(
            self.problem.bounds.ub == self.size
        )


class Rectangle(Block):
    def __init__(self, i, b, seed):
        self.rows = 25 + i + 7 * b
        self.d = (59, 73)[b]
        a, _, _ = make_biclusters(
            shape=(self.rows, self.d - self.rows),
            n_clusters=3 + i,
            noise=3.5 + b,
            minval=37,
            maxval=84,
            random_state=seed,
        )
        self.matrix = np.rint(100 * (a - 25)).astype(np.int64)
        self.reset()


class Variables(Signal):
    def __init__(self, i, b, seed):
        self.d = (50, 68)[b]
        x, y = make_regression(
            n_samples=57 + 3 * i,
            n_features=self.d,
            n_informative=9 + i,
            noise=3.2 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted((4, 7, 12, 17)[i], (54, 84)[b], seed)
    if tag == "bbob":
        return RT.Black((2, 7, 13, 20)[i], (5, 10)[b], 36140 + 10 * b + c)
    if tag == "star":
        return Boxes(i, b, c)
    if tag in ("packing", "coverage"):
        return Menu(tag, i, b, seed)
    if tag == "iris":
        return Cover((68, 86)[b], 5 + i, seed)
    if tag == "cuts":
        n = 90 + 8 * b + 2 * i
        generators = [
            lambda: nx.random_regular_graph(7, n, seed=seed),
            lambda: nx.gnm_random_graph(n, 4 * n, seed=seed),
            lambda: nx.newman_watts_strogatz_graph(n, 6, 0.26, seed=seed),
            lambda: nx.barabasi_albert_graph(n, 3, seed=seed),
        ]
        return Cut42(generators[i]())
    return {
        "communities": Communities,
        "wmodel": Interaction,
        "bicluster": Rectangle,
        "regression": Variables,
    }[tag](i, b, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 1053000000 + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (5, 10)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in block] for block in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def key(tag, obj):
    return json.dumps([tag, identity(tag, obj)], separators=(",", ":"))


def unused(obj):
    if hasattr(obj, "problem"):
        assert obj.problem.state.evaluations == 0
    else:
        assert obj.n == 0


def audit():
    # Only constructors and their metadata. Never request scores.
    keys, points, menus = set(), set(), set()
    for panel, base in [
        (panels43, 513000000),
        (panels44, 629000000),
        (reserve44, 735000000),
        (panels45, 887000000),
        (reserve45, 942000000),
    ]:
        for tag in panel.SIZES:
            for b in (0, 1):
                for i in range(panel.SIZES[tag]):
                    seed = (
                        base
                        + b * 10000000
                        + list(panel.SIZES).index(tag) * 1000000
                        + i * 30000
                    )
                    for c in range(5):
                        obj = panel.build(tag, i, b, c, seed + 10000 + c)
                        keys.add(key(tag, obj))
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
