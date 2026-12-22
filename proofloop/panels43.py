"""Prospective instance keys for v43. Construction audit never evaluates any objective."""

from functools import lru_cache
from hashlib import sha256
import json

import networkx as nx
import numpy as np
from sklearn.datasets import make_blobs, make_classification, make_regression

from .follow42 import Shifted, reserve
from .panels42 import (
    Cover,
    Cut42,
    Glyph,
    Independent,
    Matching42,
    Mirror,
    RT,
    Regression42,
    digit_rows42,
    digits,
    v34,
)

SIZES = dict(
    bits=12,
    bbob=12,
    cuts=6,
    digits=4,
    iris=6,
    independent=6,
    matching=6,
    regression=6,
    medoids=6,
    classifier=6,
)
PBO = (1, 2, 3, 6, 7, 10, 13, 14, 17, 18, 19, 24)
BBOB = (1, 3, 5, 6, 8, 10, 12, 14, 15, 17, 21, 24)
LABELS = ((3, 4, 5, 6), (3, 5, 7, 9))


@lru_cache(None)
def remaining():
    data = digits()
    rows = [np.flatnonzero(data.target == i) for i in range(10)]

    def bitmap(j):
        bits = np.packbits(data.data[j] >= 8).tobytes()
        return min(bits, bytes(x ^ 255 for x in bits))

    seen = {bitmap(j) for ids in rows for j in ids[:152]}
    seen.update(bitmap(j) for group in digit_rows42() + reserve() for j in group)
    pool = []
    for ids in rows:
        eligible = []
        for j in ids[152:]:
            image = bitmap(j)
            if image not in seen:
                eligible.append(int(j))
                seen.add(image)
        pool.append(eligible)
    selected = []
    for labels in LABELS:
        chosen = []
        for k in labels:
            assert len(pool[k]) >= 5
            chosen.append(tuple(pool[k][:5]))
            del pool[k][:5]
        selected.append(tuple(chosen))
    return tuple(selected)


class Facilities(Glyph):
    """Open a subset of sites and pay the L1 distance to the nearest one per customer."""

    def __init__(self, i, b, seed):
        self.d = (43, 59)[b]
        a, _ = make_blobs(
            n_samples=self.d, n_features=4, centers=i + 3, random_state=seed
        )
        x = np.rint(a * 100).astype(np.int64)
        self.dist = np.abs(x[:, None, :] - x[None, :, :]).sum(axis=2)
        self.price = int(np.median(self.dist))
        self.unserved = self.d * (int(self.dist.max()) + self.price + 1)
        self.reset()

    def buy(self, q):
        self.n += 1
        selected = np.asarray(q) >= 0
        value = self.unserved
        if selected.any():
            travel = int(self.dist[:, selected].min(axis=1).sum())
            value = travel + self.price * int(selected.sum())
        return value, np.where(selected, 5, -5).tolist()

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (100 * self.d)


class Classifier(Glyph):
    """Sign-constrained weights, no intercept. Each query returns one error count."""

    def __init__(self, i, b, seed):
        self.d = (41, 61)[b]
        x, y = make_classification(
            n_samples=80 + i * 8,
            n_features=self.d,
            n_informative=5 + i,
            n_redundant=2,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.labels = y.astype(np.int64)
        self.reset()

    def buy(self, q):
        self.n += 1
        signs = np.where(np.asarray(q) >= 0, 1, -1)
        pred = self.matrix @ signs >= 0
        return int(np.count_nonzero(pred != self.labels)), (5 * signs).tolist()

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / len(self.labels)


class Pairs(Matching42):
    def __init__(self, i, b, seed):
        n = 17 + i + 4 * b
        self.d = (77, 111)[b]
        graph = nx.bipartite.gnmk_random_graph(n, n + 4, self.d, seed=seed)
        self.edges = sorted(graph.edges)
        assert len(self.edges) == self.d
        self.reset()


class Signal(Regression42):
    def __init__(self, i, b, seed):
        self.d = (85, 109)[b]
        x, y = make_regression(
            n_samples=50 + 3 * i,
            n_features=self.d,
            n_informative=7 + i,
            noise=2.0 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted(PBO[i], (75, 125)[b], seed)
    if tag == "bbob":
        return RT.Black(BBOB[i], (18, 19)[b], 18360 + 10 * b + c)
    if tag == "digits":
        obj = Glyph(remaining()[b][i][c])
        obj.goal = list(map(bool, obj.goal))
        return obj
    if tag == "iris":
        return Cover((79, 101)[b], 4 + i, seed)
    if tag == "independent":
        return Independent(138 + 12 * b + 2 * i, seed, i)
    if tag == "cuts":
        n = 107 + 2 * i + 12 * b
        graphs = [
            lambda: nx.powerlaw_cluster_graph(n, 3, 0.5, seed=seed),
            lambda: nx.random_regular_graph(6, n, seed=seed),
            lambda: nx.connected_watts_strogatz_graph(n, 6, 0.21, seed=seed),
            lambda: nx.random_partition_graph(
                [n // 2, n - n // 2], 0.17, 0.05, seed=seed
            ),
            lambda: nx.random_geometric_graph(n, 0.19, seed=seed),
            lambda: nx.gnm_random_graph(n, 4 * n, seed=seed),
        ]
        return Cut42(graphs[i]())
    factory = {
        "matching": Pairs,
        "regression": Signal,
        "medoids": Facilities,
        "classifier": Classifier,
    }
    return factory[tag](i, b, seed)


def fresh(tag, b, off, flip):
    """One prior, four distinct scoring instances, repeated only for paired controls."""
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 513000000 + 10000000 * b + 1000000 * list(SIZES).index(tag) + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(obj, True) for obj in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (18, 19)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in series] for series in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def identity(tag, obj):
    if tag == "bbob":
        meta = obj.problem.meta_data
        return meta.problem_id, meta.n_variables, meta.instance
    if tag == "bits":
        return PBO.index(obj.problem.meta_data.problem_id), min(
            obj.mask, tuple(-v for v in obj.mask)
        )
    if tag == "digits":
        return obj.goal
    if tag == "iris":
        return obj.bags
    if tag == "medoids":
        return obj.dist.tolist(), obj.price
    if tag == "classifier":
        return obj.matrix.tolist(), obj.labels.tolist()
    if tag == "regression":
        return obj.matrix.tolist(), obj.signal.tolist()
    if tag == "matching":
        return [
            (u, v)
            for v, edge in enumerate(obj.edges)
            for u, other in enumerate(obj.edges[:v])
            if set(edge).intersection(other)
        ]
    return obj.d, sorted(tuple(sorted(e)) for e in obj.edges)


def audit():
    roots = []
    keys = set()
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
                    if tag in ("bbob", "bits"):
                        assert obj.problem.state.evaluations == 0
                    else:
                        assert obj.n == 0
    roots.sort()
    assert min(y - x for x, y in zip(roots, roots[1:])) >= 30000
    assert len(keys) == 10 * sum(SIZES.values())
    return dict(groups=len(roots), targets=4 * len(roots), digest=digest.hexdigest())


if __name__ == "__main__":
    print(audit())
