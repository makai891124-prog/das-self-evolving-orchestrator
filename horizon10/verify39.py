"""Recheck the decisive negative claims with disjoint unspent and spent sets, without the honest-depth shortcut."""

from .mixed import *


def feasible(goal, menu, reads, F, d, k):
    n = (1 << len(goal)) - 1
    covers = {
        sum((x >= g) << j for j, (x, g) in enumerate(zip(F[t], goal))) for t in menu
    }
    questions = {
        sum((x <= c) << j for j, x in enumerate(F[t])) for t in reads for c in F[t]
    }
    questions.discard(n)

    @lru_cache(None)
    def win(m):
        return any(z & m == m for z in covers)

    @lru_cache(None)
    def dp(a, b, h, r):
        if win(a | b):
            return True
        if not h:
            return False
        if not r and h == 1 and not win(a):
            return False
        for s in questions:
            if (
                r
                and dp(a & s, b & s, h - 1, r - 1)
                and dp(a & ~s, b & ~s, h - 1, r - 1)
            ):
                return True
            if dp(a & s, (b & s) | (a & ~s), h - 1, r) and dp(
                a & ~s, (b & ~s) | (a & s), h - 1, r
            ):
                return True
        return False

    answer = dp(n, 0, d, k)
    win.cache_clear()
    dp.cache_clear()
    return answer


def verify(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    prior = json.loads((ROOT / ("radius" + str(name) + ".json")).read_bytes())
    r = json.loads((ROOT / ("mixed" + str(name) + ".json")).read_bytes())
    U = totals(V, b)
    F = []
    for k in prior["worlds"]:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    cache = {}
    for row in r["results"]:
        checked = []
        for d, t, i, _ in row["excluded"]:
            if d != row["depth"] - 1:
                continue
            one = links[i] | {i}
            goal = tuple(map(max, zip(*(F[x] for x in one))))
            menu = one | ({t} if any(t in links[x] for x in one) else set())
            key = (i, tuple(sorted(menu)), d, row["trusted"])
            if key not in cache:
                cache[key] = feasible(goal, menu, reads[i] | {i}, F, d, row["trusted"])
            assert not cache[key]
            checked.append(t)
        assert sorted(checked) == sorted(r["candidates"])
        print(name, row["trusted"], len(checked), flush=True)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for k in (334, 336, 341):
        verify(k, Z, b)
