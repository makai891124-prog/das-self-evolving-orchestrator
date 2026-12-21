"""Synthesize reusable sufficient conditions. Widen from examples, then check entire boxes."""

from .replay import *
from ..reach.abstract import extend
from ..summit.program import parse, run

MAX = (LIMIT,) * 6 + (1, 1, LIMIT)


@lru_cache(150000)
def scope(src, k, c, t, d, v, blank):
    if c[0] == 1:
        return True
    # The closed alternative emits zero. Explore every open alternative.
    # A pilot is emitted at clock 0, before the policy is consulted.
    if t[0] == 0 and k != 0:
        return False
    now = ((max(1, t[0]), max(1, t[1])), (d[0], min(LIMIT, d[1] + 1)), (k, k))
    first = possible(src, v + now) if t[1] > 0 else (-1,)
    if extend(first) != (0,):
        return False
    if t[0] > 0 and first == (-1,):
        return True
    later = v if blank else tuple((a, LIMIT) for a, b in v)
    if t[0] == LIMIT:
        return True
    return extend(
        possible(src, later + ((t[0] + 1, LIMIT), (d[0], LIMIT), (k, k)))
    ) == (0,)


@lru_cache(160000)
def prove(key, box):
    # For joint settlement, both paths must emit action zero. Check the
    # characterization independently against the frozen relation on points.
    src, ref, k = key
    t, r, c, h, d = box[4:]
    return scope(src, k, c, t, d, box[:4], False) and scope(
        ref, k, h, r, d, ((0, 0),) * 4, True
    )


def exact(key, p):
    return prove(key, tuple(zip(p, p)))


def widen(key, p, order):
    box = list(zip(p, p))
    if not prove(key, tuple(box)):
        raise ValueError("unverified seed")
    # Erase bounds. Where erasure fails, search for a checked weaker bound.
    for i in order:
        for side, goal in enumerate((0, MAX[i])):
            start = box[i][side]

            def probe(a):
                lo, hi = box[i]
                box[i] = (lo, a) if side else (a, hi)
                return prove(key, tuple(box))

            if start == goal or probe(goal):
                continue
            while abs(goal - start) > 1:
                mid = (start + goal) // 2
                if probe(mid):
                    start = mid
                else:
                    goal = mid
            if not probe(start):
                raise ValueError("unstable oracle")
    if not prove(key, tuple(box)):
        raise ValueError("unsafe weakening")
    return tuple((i, a, b) for i, (a, b) in enumerate(box) if (a, b) != (0, MAX[i]))


def contains(g, p):
    return all(a <= p[i] <= b for i, a, b in g)


def expand(g):
    b = list(zip((0,) * 9, MAX))
    for i, l, h in g:
        if not 0 <= i < 9 or b[i] != (0, MAX[i]) or not 0 <= l <= h <= MAX[i]:
            raise ValueError("guard")
        b[i] = (l, h)
    return tuple(b)


def loadbook(rows):
    book = {}
    for key, guards in rows:
        for g in guards:
            if not prove(tuple(key), expand(g)):
                raise ValueError("invalid cached proof")
        book[tuple(key)] = guards
    return book


def match(book, key, p):
    return any(contains(g, p) for g in book.get(key, ()))


def train(seeds, order):
    book = {}
    for key, p in seeds:
        if not match(book, key, p) and exact(key, p):
            g = widen(key, p, order)
            gs = book.setdefault(key, [])
            gs[:] = [
                h
                for h in gs
                if not all(
                    expand(g)[i][0] <= a <= b <= expand(g)[i][1]
                    for i, (a, b) in enumerate(expand(h))
                )
            ]
            gs.append(g)
    return book


@lru_cache(50000)
def prediction(src, p, k):
    r = run(parse(src, "ask"), *p, k)
    if type(r) not in (bool, int) or r not in (0, 1):
        raise ValueError("bit")
    return int(r)
