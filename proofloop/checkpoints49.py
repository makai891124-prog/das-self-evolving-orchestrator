"""Separate v49c structural holdout. Auditing never requests an objective value."""

from functools import lru_cache
from hashlib import sha256
from random import Random

import networkx as nx
import numpy as np

from . import panels47 as base, reserve47, panels48, reserve48, panels49, reserve49

SIZES = dict.fromkeys(panels49.SIZES, 2)
DIM = (9, 14)
identity, key, unused = panels49.identity, panels49.key, panels49.unused


@lru_cache(None)
def allocation():
    former, prior_pool = panels49.allocation()
    pool = tuple(idx for g in sorted(former) for idx in former[g])
    assert len(set(pool)) == 435 and not set(pool).intersection(prior_pool)
    rows = list(prior_pool)
    Random(497381).shuffle(rows)
    needs = {}
    for b in range(2):
        for i in range(2):
            for c in range(5):
                needs[b, i, c] = tuple(rows.pop() for _ in range(5 + i + b))
    assert len(rows) == 14
    return needs, pool


class Assignment(panels49.Assignment):
    width = 5
    source49c = True

    def __init__(self, i, b, c, seed):
        needs, pool = allocation()
        self.requests = needs[b, i, c]
        self.d = self.width * len(self.requests)
        self.options = tuple(Random(seed).sample(pool, 32 * len(self.requests)))
        self.reset()

    def decode(self, q):
        slots = base.Star.decode(self, q)
        return [self.options[32 * i + k] for i, k in enumerate(slots)]


class Upgrade(panels49.Upgrade):
    """Charge three or four even when a cheap upgrade was previously available."""

    def __init__(self, slot, b, seed):
        super().__init__(slot, b, seed)
        self.edges = [
            (u, v, old, new, 3 + cost % 2) for u, v, old, new, cost in self.edges
        ]
        self.price = np.asarray([e[-1] for e in self.edges], dtype=np.int32)
        assert set(self.price) <= {3, 4}


def build(tag, i, b, c, seed):
    slot = ((0, 3), (1, 2))[b][i]
    if tag == "assignment":
        return Assignment(i, b, c, seed)
    if tag == "mst":
        return Upgrade(slot, b, seed)
    if tag == "bbob":
        return base.RT.Black(((5, 12), (16, 24))[b][i], DIM[b], 61410 + 10 * b + c)
    if tag == "bits":
        return base.Shifted(((1, 10), (4, 16))[b][i], (78, 114)[b], seed)
    if tag == "star":
        return panels49.Boxes(slot, b, c, 2)
    if tag == "iris":
        return base.Cover((71, 91)[b], (4, 9)[i], seed)
    if tag == "cuts":
        n = 58 + 12 * b + 4 * i
        graph = (
            nx.powerlaw_cluster_graph(n, 3, 0.45, seed=seed)
            if i
            else nx.connected_watts_strogatz_graph(n, 8, 0.16, seed=seed)
        )
        return base.Cut42(graph)
    return base.build(tag, slot, b, c, seed)


def fresh(tag, b, off, flip):
    assert b in (0, 1) and not (tag == "bbob" and flip)
    for i in range(SIZES[tag]):
        s = 1964000000 + b * 20000000 + list(SIZES).index(tag) * 1000000 + i * 30000
        group = [build(tag, i, b, c, s + 10000 + c) for c in range(5)]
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


def labels(tag, obj):
    if tag != "assignment" or not getattr(obj, "source49c", False):
        yield from panels49.labels(tag, obj)
        return
    yield "identity", key(tag, obj)
    assert len(set(obj.options)) == len(obj.options) and set(obj.options) <= set(
        allocation()[1]
    )
    assert not set(obj.requests).intersection(allocation()[1])
    for index in obj.requests:
        yield "demand49", index
    yield "supply49", frozenset(obj.options)
    for n in range(32):
        word = [5 if int(x) else -5 for x in format(n, "05b")]
        assert obj.decode(word * len(obj.requests)) == list(obj.options[n::32])


def audit():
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
        reserve47,
        panels48,
        reserve48,
        panels49,
        reserve49,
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
    assert sum(h[0] == "identity" for h in construction) == prior == 4900 + 560 + 420
    old_groups = len(roots)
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
    assert n == 2 * sum(SIZES.values()) == 56
    assert sum(h[0] == "identity" for h in construction) == prior + 5 * n
    assert sum(h[0] == "demand49" for h in construction) == 555
    assert sum(h[0] == "network49" for h in construction) == 90
    return dict(previous=prior, groups=n, targets=4 * n, digest=digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
