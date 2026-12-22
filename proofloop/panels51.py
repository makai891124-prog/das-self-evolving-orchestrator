"""v51 constructor-only holdout. No objective queries or policy imports."""

from functools import lru_cache
from hashlib import sha256
from random import Random
import json

import networkx as nx
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.sparse import csr_matrix
from sklearn.datasets import make_s_curve

from . import panels50 as prev, reserve50

base = prev.base
SIZES = dict.fromkeys(prev.SIZES, 4)
START = (1455000000, 1689000000)
DIM = (9, 11)
unused = prev.unused


@lru_cache(None)
def network(name):
    source = {
        "les_miserables": nx.les_miserables_graph,
        "karate": nx.karate_club_graph,
        "davis": nx.davis_southern_women_graph,
    }[name]()
    labels = {v: i for i, v in enumerate(sorted(source))}
    edges = tuple(sorted(tuple(sorted((labels[u], labels[v]))) for u, v in source.edges))
    assert nx.is_connected(source) and len(edges) == len(set(edges))
    return len(labels), edges


class Social(prev.panels49.Upgrade):
    """Discount decisions on connected spanning subgraphs of published networks."""

    def __init__(self, slot, b, seed, repeat):
        self.source = ("karate", "davis")[b] if repeat else "les_miserables"
        self.nodes, support = network(self.source)
        self.d = (48 + 4 * slot + 6 * b) if repeat else (90 + 5 * slot + 10 * b)
        rng = Random(seed)
        pool = list(support)
        rng.shuffle(pool)
        forest = nx.utils.UnionFind(range(self.nodes))
        tree, spare = [], []
        for u, v in pool:
            if forest[u] == forest[v]:
                spare.append((u, v))
            else:
                tree.append((u, v))
                forest.union(u, v)
        assert len(tree) == self.nodes - 1 < self.d < len(pool)
        graph = sorted(tree + spare[: self.d - len(tree)])
        self.edges = [
            (u, v, rng.randint(13, 22), rng.randint(1, 8), rng.randint(1, 4))
            for u, v in graph
        ]
        self.order = list(range(self.d))
        rng.shuffle(self.order)
        row, col, initial, upgraded, price = zip(*self.edges)
        self.graph = csr_matrix(
            (np.asarray(initial, dtype=np.int32), (row, col)),
            shape=(self.nodes, self.nodes),
        )
        self.upgraded = np.asarray(upgraded, dtype=np.int32)
        self.price = np.asarray(price, dtype=np.int32)
        assert self.graph.nnz == self.d
        assert tuple(self.graph.indices) == col and tuple(self.graph.data) == initial
        self.reset()


@lru_cache(None)
def vectors():
    raw = make_s_curve(n_samples=1024, noise=0.23, random_state=510339)[0]
    scaled = 1000 * (raw - raw.min(axis=0)) / np.ptp(raw, axis=0)
    assert np.min(np.abs(scaled - np.floor(scaled) - 0.5)) > 1e-6
    x = np.rint(scaled).astype(np.int64)
    assert x.shape == (1024, 3) and len(np.unique(x, axis=0)) == 1024
    x.flags.writeable = False
    return x


@lru_cache(None)
def allocation():
    rows = list(range(len(vectors())))
    Random(510907).shuffle(rows)
    needs = {}
    sizes = (((6, 7, 7, 8), (7, 7, 8, 8)), ((6, 7, 7), (7, 8, 8)))
    for repeat, pair in enumerate(sizes):
        for b, config in enumerate(pair):
            for i, n in enumerate(config):
                for c in range(5):
                    needs[repeat, b, i, c] = tuple(rows.pop() for _ in range(n))
    assert len(rows) == 519
    return needs, (tuple(rows[:260]), tuple(rows[260:]))


class Assignment(prev.panels48.Assignment):
    source51 = True

    def __init__(self, i, b, c, seed, repeat):
        needs, pools = allocation()
        self.requests = needs[repeat, b, i, c]
        self.d = self.width * len(self.requests)
        self.repeat = repeat
        self.options = tuple(Random(seed).sample(pools[repeat], 16 * len(self.requests)))
        self.reset()

    def buy(self, q):
        self.n += 1
        demand = vectors()[list(self.requests)]
        supply = vectors()[self.decode(q)]
        cost = np.abs(demand[:, None, :] - supply[None, :, :]).sum(axis=2)
        row, col = linear_sum_assignment(cost)
        return int(cost[row, col].sum()), [5 if x >= 0 else -5 for x in q]

    finish = prev.Assignment.finish


def _build(tag, i, b, c, seed, repeat):
    slot = i + b * repeat
    if tag == "assignment":
        return Assignment(i, b, c, seed, repeat)
    if tag == "mst":
        return Social(slot, b, seed, repeat)
    if tag == "bbob":
        return base.RT.Black(
            (4, 8, 15, 23)[slot], DIM[b], 71500 + 2400 * repeat + 10 * b + c
        )
    if tag == "bits":
        return base.Shifted((1, 7, 12, 16)[slot], (84, 111)[b], seed)
    if tag == "star":
        return prev.panels49.Boxes(slot, b, c, 5 + repeat)
    if tag == "iris":
        return base.Cover((73, 97)[b], 4 + slot, seed)
    return prev._build(tag, i, b, c, seed, repeat)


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
    if tag == "assignment" and getattr(obj, "source51", False):
        source = sha256(vectors().astype("<i8").tobytes()).hexdigest()
        return obj.requests, obj.options, source
    return prev.identity(tag, obj)


def key(tag, obj):
    return json.dumps([tag, identity(tag, obj)], separators=(",", ":"))


def labels(tag, obj):
    if tag != "assignment" or not getattr(obj, "source51", False):
        if tag == "mst" and hasattr(obj, "source"):
            support = network(obj.source)[1]
            assert {(u, v) for u, v, *_ in obj.edges} <= set(support)
        yield from prev.labels(tag, obj)
        return
    yield "identity", key(tag, obj)
    assert len(set(obj.options)) == len(obj.options)
    pools = allocation()[1]
    assert set(obj.options) <= set(pools[obj.repeat])
    assert not set(obj.requests).intersection(pools[0] + pools[1])
    for index in obj.requests:
        yield "demand51", index
    yield "supply51", frozenset(obj.options)
    for n in range(16):
        word = [5 if int(x) else -5 for x in format(n, "04b")]
        assert obj.decode(word * len(obj.requests)) == list(obj.options[n::16])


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
        prev.reserve47,
        prev.panels48,
        prev.reserve48,
        prev.panels49,
        prev.reserve49,
        prev.checkpoints49,
        prev,
        reserve50,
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
    assert sum(h[0] == "identity" for h in construction) == prior == 7210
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
    assert sum(h[0] == "demand51" for h in construction) == (290, 505)[repeat]
    assert sum(h[0] == "network49" for h in construction) == (200, 230)[repeat]
    assert sum(h[0] == "free50" for h in construction) == (110, 140)[repeat]
    return dict(previous=prior, groups=n, targets=4 * n, digest=digest.hexdigest())


def audit():
    return _audit(0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
