"""Construct the full graph of terminal pairs that need no answers. Outage-proof triples are triangles."""

from .outage import *


def graph40(name, Z, b):
    F, data, options = setup40(name, Z, b)
    n = len(F)
    adj = []
    whole = (1 << n) - 1
    supports = [row[-1][0] for row in data.values()]
    for x in range(n):
        ys = whole ^ (1 << x)
        for s in supports:
            if not (s >> x) & 1:
                ys &= s
                if not ys:
                    break
        adj.append(ys)
    edges = []
    triangle_count = 0
    example = None
    for x, m in enumerate(adj):
        for b1 in atoms(m & ~((1 << (x + 1)) - 1)):
            y = b1.bit_length() - 1
            assert (adj[y] >> x) & 1
            edges.append((x, y))
            third = m & adj[y] & ~((1 << (y + 1)) - 1)
            triangle_count += third.bit_count()
            if example is None and third:
                example = (x, y, third.bit_length() - 1)
    # Each start needs two distinct individually sufficient terminals.
    # Exact branch: every solution must contain at least "need" of this row's remaining candidates.
    calls = Counter()

    @lru_cache(None)
    def cover(chosen, remaining):
        calls[remaining] += 1
        lacking = [
            (s & ~chosen, 2 - (s & chosen).bit_count())
            for s in supports
            if (s & chosen).bit_count() < 2
        ]
        if not lacking:
            return tuple(t.bit_length() - 1 for t in atoms(chosen))
        if any(k > remaining or k > s.bit_count() for s, k in lacking):
            return None
        s, k = min(lacking, key=lambda p: p[0].bit_count())
        items = sorted(atoms(s), key=lambda z: -sum(bool(z & m) for m, _ in lacking))
        for add in combinations(items, k):
            z = cover(chosen | sum(add), remaining - k)
            if z:
                return z

    if example is None:
        for limit in range(4, 18):
            example = cover(0, limit)
            if example is not None:
                break
        assert example and len(example) == limit
    cover.cache_clear()
    witnesses = {}
    for i, (one, two, goal, q, levels) in data.items():
        assert not any(all(x >= g for x, g in zip(F[t], goal)) for t in one)
        good = [
            t for t in example if t in two and all(x >= g for x, g in zip(F[t], goal))
        ]
        assert len(good) >= 2
        witnesses[i] = good
    print(name, len(edges), triangle_count, example, flush=True)
    return dict(
        vertices=n,
        edges=len(edges),
        triangles=triangle_count,
        example=example,
        covered=witnesses,
    )


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    put(ROOT / "insurance40.json", {str(i): graph40(i, Z, b) for i in (334, 336, 341)})
