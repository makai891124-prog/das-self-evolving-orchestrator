"""Untouched follow-up targets. Only deterministic construction checks run in this module."""

from functools import lru_cache
from random import Random

from sklearn.datasets import make_regression
import numpy as np
import networkx as nx

from .panels42 import (
    SIZES42,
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

SIZES = dict(SIZES42)


@lru_cache(None)
def reserve():
    data = digits()
    rows = [np.flatnonzero(data.target == i) for i in range(10)]

    def signature(j):
        image = np.packbits(data.data[j] >= 8).tobytes()
        return min(image, bytes(x ^ 255 for x in image))

    used = {signature(j) for ids in rows for j in ids[:152]}
    used.update(signature(j) for ids in digit_rows42() for j in ids)
    result = []
    for ids in rows:
        chosen = []
        for j in ids[152:]:
            h = signature(j)
            if h not in used:
                chosen.append(int(j))
                used.add(h)
                if len(chosen) == 10:
                    break
        assert len(chosen) == 10
        result.append(tuple(chosen))
    return tuple(result)


class Shifted(RT.Bits):
    """Disjoint per-instance bit masks on canonical PBO functions."""

    def __init__(self, fid, d, seed):
        super().__init__(fid, d, 1)
        rng = Random(seed)
        self.mask = tuple(rng.choice((-1, 1)) for _ in range(d))

    def buy(self, q):
        z = [5 if v >= 0 else -5 for v in q]
        raw = [s * v for s, v in zip(self.mask, z, strict=True)]
        loss, _ = super().buy(raw)
        return loss, z


class Pairs(Matching42):
    def __init__(self, i, b, seed):
        n = 18 + i + 3 * b
        self.d = (91, 93)[b]
        g = nx.bipartite.gnmk_random_graph(n, n + 5, self.d, seed=seed)
        self.edges = sorted(g.edges)
        assert len(self.edges) == self.d
        self.reset()


class Signal(Regression42):
    def __init__(self, i, b, seed):
        self.d = (67, 71)[b]
        x, y = make_regression(
            n_samples=46 + 2 * i,
            n_features=self.d,
            n_informative=6 + i,
            noise=2.0 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()


def build(tag, i, b, c, seed):
    if tag == "bits":
        return Shifted(i + 1, (196, 256)[b], seed)
    if tag == "bbob":
        return RT.Black(i + 1, (14, 17)[b], 16320 + b * 10 + c)
    if tag == "digits":
        obj = Glyph(reserve()[i][5 * b + c])
        obj.goal = list(map(bool, obj.goal))
        return obj
    if tag == "iris":
        return Cover((69, 73)[b], 4 + i, seed)
    if tag == "independent":
        return Independent(106 + 2 * i + 16 * b, seed, i)
    if tag == "matching":
        return Pairs(i, b, seed)
    if tag == "regression":
        return Signal(i, b, seed)
    assert tag == "cuts"
    n = ((51, 53, 55, 57, 59, 61, 63, 65), (83, 85, 87, 89, 95, 97, 99, 105))[b][i]
    generators = [
        lambda: nx.gnp_random_graph(n, 0.17, seed=seed),
        lambda: nx.barabasi_albert_graph(n, 4, seed=seed),
        lambda: nx.random_regular_graph(6 + 2 * b, n, seed=seed),
        lambda: nx.connected_watts_strogatz_graph(n, 6, 0.34, seed=seed),
    ]
    return Cut42(generators[i % 4]())


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 371000000 + 10000000 * b + 1000000 * list(SIZES).index(tag) + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            group = [Mirror(x, True) for x in group]

        def task(c, j, targets=group, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = targets[c]
            d = (14, 17)[b] if tag == "bbob" else obj.d
            query = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                query = tuple([[-x for x in q] for q in series] for series in query)
            return tag, str(index), off, obj, query, bool(j % 2)

        yield i, task, s


def audit():
    keys = set()
    roots = set()
    dimensions = {}
    for tag in SIZES:
        for b in (0, 1):
            for i, task, s in fresh(tag, b, False, False):
                assert s not in roots
                roots.add(s)
                for c in range(5):
                    row = task(c, 0 if c == 0 else 10 + c)
                    assert row[:3] == (tag, str(i), False)
                    obj = row[3]
                    d = len(row[4][0][0])
                    source = (tag, 0 if tag == "digits" else b)
                    assert dimensions.setdefault(d, source) == source
                    if tag == "bbob":
                        meta = obj.problem.meta_data
                        h = (meta.problem_id, meta.n_variables, meta.instance)
                    elif tag == "bits":
                        h = min(obj.mask, tuple(-x for x in obj.mask))
                    elif tag == "digits":
                        h = tuple(obj.goal)
                    elif tag == "iris":
                        h = tuple(obj.bags)
                    elif tag == "regression":
                        h = (obj.matrix.tobytes(), obj.signal.tobytes())
                    elif tag == "matching":
                        h = tuple(
                            (u, v)
                            for v, edge in enumerate(obj.edges)
                            for u, other in enumerate(obj.edges[:v])
                            if set(edge).intersection(other)
                        )
                    else:
                        h = (obj.d, tuple(sorted(tuple(sorted(e)) for e in obj.edges)))
                    assert (tag, h) not in keys
                    keys.add((tag, h))
                    if tag in ("bbob", "bits"):
                        assert obj.problem.state.evaluations == 0
                    else:
                        assert obj.n == 0
    ordered = sorted(roots)
    assert min(y - x for x, y in zip(ordered, ordered[1:])) >= 30000
    assert len(keys) == 10 * sum(SIZES.values())
    return dict(groups=len(roots), targets=4 * len(roots), dimensions=len(dimensions))


if __name__ == "__main__":
    print(audit())
