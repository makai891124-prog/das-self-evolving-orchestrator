"""Preassigned panel keys. The generator never evaluates a policy or inspects a solution."""

from functools import lru_cache

import networkx as nx
import numpy as np
from sklearn.datasets import make_regression

from .scope41.blind import Cover, Glyph, Independent, Mirror, RT, digits, v34

SIZES42 = dict(
    bits=25,
    bbob=24,
    cuts=8,
    digits=10,
    iris=10,
    independent=8,
    matching=8,
    regression=8,
)
PBO42 = ((33, 34, 35, 39, 40), (45, 46, 47, 48, 49))


@lru_cache(None)
def digit_rows42():
    # A different row ID may describe exactly the same thresholded bitmap.
    data = digits()
    rows = [np.flatnonzero(data.target == i) for i in range(10)]

    def signature(j):
        image = np.packbits(data.data[j] >= 8).tobytes()
        return min(image, bytes(x ^ 255 for x in image))

    seen = {signature(j) for ids in rows for j in ids[:152]}
    result = []
    for ids in rows:
        selected = []
        for j in ids[152:]:
            h = signature(j)
            if h not in seen:
                selected.append(int(j))
                seen.add(h)
                if len(selected) == 10:
                    break
        assert len(selected) == 10
        result.append(tuple(selected))
    return tuple(result)


class Cut42(RT.Cut):
    def __init__(self, graph):
        self.d = len(graph)
        assert set(graph) == set(range(self.d))
        self.edges = list(graph.edges)
        self.reset()


class Matching42(Glyph):
    """Select edges with unit endpoint capacities. Minimize excess then maximize size."""

    def __init__(self, i, b, seed):
        n = 13 + i + 4 * b
        self.d = 3 * n + 3
        graph = nx.bipartite.gnmk_random_graph(n, n + 3, self.d, seed=seed)
        self.edges = sorted(graph.edges)
        assert len(self.edges) == self.d
        self.reset()

    def buy(self, q):
        self.n += 1
        z = [5 if v >= 0 else -5 for v in q]
        touched = set()
        k = 0
        for value, pair in zip(z, self.edges, strict=True):
            if value > 0:
                touched.update(pair)
                k += 1
        return (2 * k - len(touched)) * (self.d + 1) - k, z

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / self.d


class Regression42(Glyph):
    """Use a binary support with one fixed nonzero coefficient to fit a generated signal."""

    def __init__(self, i, b, seed):
        self.d = (42, 66)[b]
        x, y = make_regression(
            n_samples=36 + 3 * i,
            n_features=self.d,
            n_informative=5 + i,
            noise=2.0 + b,
            random_state=seed,
        )
        self.matrix = np.rint(100 * x).astype(np.int64)
        self.signal = np.rint(100 * y).astype(np.int64)
        self.reset()

    def buy(self, q):
        self.n += 1
        z = (np.asarray(q) >= 0).astype(np.int64)
        residual = 50 * (self.matrix @ z) - self.signal
        return int(np.abs(residual).sum()), (10 * z - 5).tolist()

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / (100 * len(self.signal))


def build42(tag, i, b, c, seed):
    if tag == "bits":
        return RT.Bits(i + 1, (144, 169)[b], PBO42[b][c])
    if tag == "bbob":
        return RT.Black(i + 1, (13, 15)[b], 14920 + 10 * b + c)
    if tag == "digits":
        obj = Glyph(digit_rows42()[i][5 * b + c])
        obj.goal = list(map(bool, obj.goal))
        return obj
    if tag == "iris":
        return Cover((60, 84)[b], 5 + i, seed)
    if tag == "independent":
        return Independent(52 + 6 * i + 10 * b, seed, i)
    if tag == "matching":
        return Matching42(i, b, seed)
    if tag == "regression":
        return Regression42(i, b, seed)
    assert tag == "cuts"
    n = 48 + 6 * i + 10 * b
    graphs = [
        lambda: nx.waxman_graph(n, beta=0.42, alpha=0.32, seed=seed),
        lambda: nx.newman_watts_strogatz_graph(n, 6, 0.27, seed=seed),
        lambda: nx.extended_barabasi_albert_graph(n, 3, 0.12, 0.06, seed=seed),
        lambda: nx.stochastic_block_model(
            [n // 2] * 2, [[0.21, 0.06], [0.06, 0.27]], seed=seed
        ),
    ]
    return Cut42(graphs[i % 4]())


def fresh42(tag, b, off, flip):
    """Yield independent history and four targets. Only repeat for paired controls."""
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES42[tag]):
        s = 244000000 + b * 10000000 + list(SIZES42).index(tag) * 1000000 + i * 30000
        targets = [build42(tag, i, b, c, s + 10000 + c) for c in range(5)]
        if flip:
            targets = [Mirror(obj, True) for obj in targets]

        def task(c, j, group=targets, index=i, seed=s):
            assert 0 <= c <= 4 and 0 <= j < 100
            obj = group[c]
            d = (13, 15)[b] if tag == "bbob" else obj.d
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in q] for q in series] for series in design)
            return tag, str(index), off, obj, design, bool(j % 2)

        yield i, task, s


def audit42():
    """Count construction identities only, without querying any blind objective."""
    keys = set()
    seeds = set()
    for tag in SIZES42:
        for b in (0, 1):
            for i, task, s in fresh42(tag, b, False, False):
                for c in range(5):
                    row = task(c, 0 if not c else 10 + c)
                    assert row[:3] == (tag, str(i), False)
                    obj = row[3]
                    if tag in ("bits", "bbob"):
                        meta = obj.problem.meta_data
                        assert not obj.problem.state.evaluations
                        h = (meta.problem_id, meta.n_variables, meta.instance)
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
                    for j in range(100):
                        design = s + 100 * c + j
                        assert design not in seeds
                        seeds.add(design)
                    if tag not in ("bbob", "bits"):
                        assert obj.n == 0
    assert len(keys) == 10 * sum(SIZES42.values())
    return dict(groups=len(keys) // 5, targets=len(keys) * 4 // 5, reserved=len(seeds))


if __name__ == "__main__":
    print(audit42())
