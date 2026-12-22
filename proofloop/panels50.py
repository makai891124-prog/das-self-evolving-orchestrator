"""v50 held-out constructors and structural checks. Never call a scoring function here."""

from functools import lru_cache
from hashlib import sha256
from random import Random
import json

import ioh
import numpy as np
from scipy.optimize import linear_sum_assignment
from sklearn.datasets import make_swiss_roll

from . import (
    panels47 as base,
    reserve47,
    panels48,
    reserve48,
    panels49,
    reserve49,
    checkpoints49,
)

SIZES = dict.fromkeys([*panels49.SIZES, "gset"], 4)
START = (2004000000, 2071000000)
DIM = (8, 12)
unused = base.unused


class Gset(base.RT.Bits):
    """Constrain vertices outside a free subset. IOH scores the full vector."""

    def __init__(self, i, b, seed, repeat):
        self.fid = 2003 + b if repeat else 2000 + (i + 2 * b) % 3
        self.problem = ioh.get_problem(self.fid, problem_class=ioh.ProblemClass.GRAPH)
        assert (
            self.problem.meta_data.n_variables == 800
            and self.problem.meta_data.problem_id == self.fid
        )
        self.d = 60 + 8 * i + 16 * b
        rng = Random(seed)
        vertices = list(range(800))
        rng.shuffle(vertices)
        self.free = tuple(vertices[: self.d])
        pins = [-1] * 800
        for v in vertices[self.d :]:
            pins[v] = rng.randrange(2)
        self.pins = tuple(pins)
        assert set(self.pins) == {-1, 0, 1}

    def decode(self, q):
        bits = list(self.pins)
        for vertex, value in zip(self.free, q, strict=True):
            bits[vertex] = int(value >= 0)
        return bits

    def buy(self, q):
        return -self.problem(self.decode(q)), [5 if x >= 0 else -5 for x in q]


@lru_cache(None)
def vectors():
    raw = make_swiss_roll(n_samples=720, noise=0.4, random_state=500129)[0]
    scaled = 1000 * (raw - raw.min(axis=0)) / np.ptp(raw, axis=0)
    assert np.min(np.abs(scaled - np.floor(scaled) - 0.5)) > 1e-5
    x = np.rint(scaled).astype(np.int64)
    assert x.shape == (720, 3) and len(np.unique(x, axis=0)) == 720
    x.flags.writeable = False
    return x


@lru_cache(None)
def allocation():
    rows = list(range(len(vectors())))
    Random(501307).shuffle(rows)
    needs = {}
    for repeat, sizes in enumerate(
        (((6, 7, 7, 8), (7, 7, 8, 8)), ((6, 7, 7), (7, 8, 8)))
    ):
        for b, config in enumerate(sizes):
            for i, n in enumerate(config):
                for c in range(5):
                    needs[repeat, b, i, c] = tuple(rows.pop() for _ in range(n))
    assert len(rows) == 215
    return needs, tuple(rows)


class Assignment(panels48.Assignment):
    source50 = True

    def __init__(self, i, b, c, seed, repeat):
        needs, pool = allocation()
        self.requests = needs[repeat, b, i, c]
        self.d = self.width * len(self.requests)
        self.options = tuple(Random(seed).sample(pool, 16 * len(self.requests)))
        self.reset()

    def buy(self, q):
        self.n += 1
        requested = vectors()[list(self.requests)]
        offered = vectors()[self.decode(q)]
        cost = np.abs(requested[:, None, :] - offered[None, :, :]).sum(axis=2)
        row, col = linear_sum_assignment(cost)
        return int(cost[row, col].sum()), [5 if x >= 0 else -5 for x in q]

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(v for v, x in paid) / (3000 * len(self.requests))


def _build(tag, i, b, c, seed, repeat):
    slot = i + b * repeat
    if tag == "gset":
        return Gset(slot, b, seed, repeat)
    if tag == "assignment":
        return Assignment(i, b, c, seed, repeat)
    if tag == "mst":
        return panels49.Upgrade(slot, b, seed)
    if tag == "bbob":
        return base.RT.Black(
            (1, 7, 17, 20)[slot], DIM[b], 65460 + 2200 * repeat + 10 * b + c
        )
    if tag == "bits":
        return base.Shifted((2, 5, 11, 15)[slot], (81, 108)[b], seed)
    if tag == "star":
        return panels49.Boxes(slot, b, c, 3 + repeat)
    if tag == "iris":
        return base.Cover((70, 94)[b], 4 + slot, seed)
    return base.build(tag, slot, b, c, seed)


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
    if tag == "gset":
        return obj.fid, obj.free, obj.pins
    if tag == "assignment" and getattr(obj, "source50", False):
        source = sha256(vectors().astype("<i8").tobytes()).hexdigest()
        return obj.requests, obj.options, source
    return panels49.identity(tag, obj)


def key(tag, obj):
    return json.dumps([tag, identity(tag, obj)], separators=(",", ":"))


def labels(tag, obj):
    if tag == "gset":
        yield "identity", key(tag, obj)
        yield "free50", obj.fid, frozenset(obj.free)
        assert set(obj.free) == {i for i, x in enumerate(obj.pins) if x == -1}
        assert len(set(obj.free)) == obj.d
        a, b = (obj.decode([v] * obj.d) for v in (-5, 5))
        assert set(a) == set(b) == {0, 1}
        assert {i for i, (u, v) in enumerate(zip(a, b)) if u != v} == set(obj.free)
        for j, v in enumerate(obj.free):
            q = [-5] * obj.d
            q[j] = 5
            changed = obj.decode(q)
            assert changed[v] == 1
            changed[v] = 0
            assert changed == a
    elif tag == "assignment" and getattr(obj, "source50", False):
        yield "identity", key(tag, obj)
        assert len(set(obj.options)) == len(obj.options)
        assert set(obj.options) <= set(allocation()[1])
        assert not set(obj.requests).intersection(allocation()[1])
        for index in obj.requests:
            yield "demand50", index
        yield "supply50", frozenset(obj.options)
        for n in range(16):
            word = [5 if int(x) else -5 for x in format(n, "04b")]
            assert obj.decode(word * len(obj.requests)) == list(obj.options[n::16])
    else:
        yield from checkpoints49.labels(tag, obj)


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
        reserve47,
        panels48,
        reserve48,
        panels49,
        reserve49,
        checkpoints49,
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
    assert sum(h[0] == "identity" for h in construction) == prior == 6160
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
    assert sum(h[0] == "demand50" for h in construction) == (290, 505)[repeat]
    assert sum(h[0] == "network49" for h in construction) == (130, 160)[repeat]
    assert sum(h[0] == "free50" for h in construction) == (40, 70)[repeat]
    assert {h[1] for h in construction if h[0] == "free50"} == set(
        range(2000, 2003 + 2 * repeat)
    )
    return dict(previous=prior, groups=n, targets=4 * n, digest=digest.hexdigest())


def audit():
    return _audit(0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
