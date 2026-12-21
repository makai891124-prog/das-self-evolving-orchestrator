"""Compare normalized Latin triples under shared border-preserving permutations."""

from functools import lru_cache
from itertools import permutations
from .symbol_cover import check


@lru_cache(None)
def symmetries(borders):
    n = len(borders[0])
    if n > 10:
        raise ValueError("finite enumeration supports order at most ten")
    result = []
    for tail in permutations(range(1, n)):
        p = (0,) + tail
        if all(p[b[i]] == b[p[i]] for b in borders for i in range(n)):
            result.append(p)
    return tuple(result)


def apply_common(triple, p):
    n = len(p)
    inverse = [p.index(i) for i in range(n)]
    return tuple(
        tuple(p[grid[x * n + y]] for x in inverse for y in inverse) for grid in triple
    )


def representative(triple):
    n = check(triple)
    if any(tuple(g[:n]) != tuple(range(n)) for g in triple):
        raise ValueError("expected normalized top rows")
    borders = tuple(tuple(g[::n]) for g in triple)
    return min(apply_common(triple, p) for p in symmetries(borders))
