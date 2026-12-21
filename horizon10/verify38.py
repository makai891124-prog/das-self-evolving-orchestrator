"""Alternative minimax check of each depth-five obstruction. No complementary or duplicate child pruning."""

from .robust import *


def independently(goal, menu, reads, F):
    m = (1 << len(goal)) - 1
    good = {
        sum((v >= g) << j for j, (v, g) in enumerate(zip(F[t], goal))) for t in menu
    }
    probes = {
        sum((v <= c) << j for j, v in enumerate(F[t])) for t in reads for c in F[t]
    }
    probes.discard(m)

    @lru_cache(None)
    def common(v):
        return any(v & x == v for x in good)

    @lru_cache(None)
    def solve(u, v, d):
        # u is consistent with no errors, v with at most one error (including u).
        if common(v):
            return True
        if not d or (d == 1 and not common(u)):
            return False
        for s in probes:
            if solve(u & s, u | (v & s), d - 1) and solve(u & ~s, u | (v & ~s), d - 1):
                return True
        return False

    answer = solve(m, m, 5)
    common.cache_clear()
    solve.cache_clear()
    return answer


def verify38(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    source = json.loads((ROOT / ("shared" + str(name) + ".json")).read_bytes())
    F = []
    U = totals(V, b)
    for k in source["worlds"]:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    claims = json.loads((ROOT / ("bound" + str(name) + ".json")).read_bytes())[
        "impossible5"
    ]
    assert len(claims) == 9
    for t, d in claims.items():
        i = d["start"]
        one = links[i] | {i}
        can = any(int(t) in links[k] or int(t) == k for k in one)
        assert d["available"] == can
        menu = one | ({int(t)} if can else set())
        goal = tuple(map(max, zip(*(F[x] for x in one))))
        assert not independently(goal, menu, reads[i] | {i}, F)
    print(name, len(claims), "verified exclusions", flush=True)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for k in (334, 336, 341):
        verify38(k, Z, b)
