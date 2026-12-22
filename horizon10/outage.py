"""An extra terminal can disappear after all questions. The final choice sees the outage."""

from .mixed import *
from itertools import combinations


def setup40(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    prior = json.loads((ROOT / ("radius" + str(name) + ".json")).read_bytes())
    U = totals(V, b)
    F = []
    for k in prior["worlds"]:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    data = {}
    common = [(1 << len(V)) - 1] * 5
    for key in prior["starts"]:
        i = int(key)
        one = links[i] | {i}
        two = one.union(*(links[t] for t in one))
        goal = tuple(map(max, zip(*(F[t] for t in one))))
        q = reads[i] | {i}
        levels = surfaces(F, goal, one, two, q)
        data[i] = one, two, goal, q, levels
        common = [s & m for s, m in zip(common, levels)]
    assert [m.bit_count() for m in common] == [0, 0, 0, 1, 9]
    return F, data, [bit.bit_length() - 1 for bit in atoms(common[4])]


def investigate(name, Z, b):
    F, data, options = setup40(name, Z, b)
    n = len(F)
    pairlist = list(combinations(options, 2))

    @lru_cache(None)
    def dp(i, mask, d, k):
        one, two, goal, q, _ = data[i]
        dummy = [v if (mask >> j) & 1 else v - 1 for j, v in enumerate(goal)]
        return solve39(F + [dummy], goal, q, one | {n})(d, k)

    def test(pair, d, k):
        def order(i):
            lev = data[i][-1]
            return sum(not (m >> v & 1) for m in lev for v in pair)

        plans = {}
        for i in sorted(data, key=order, reverse=True):
            one, two, goal, q, _ = data[i]
            mask = 0
            if all(t in two for t in pair):
                mask = sum(
                    (min(F[t][j] for t in pair) >= v) << j for j, v in enumerate(goal)
                )
            path = dp(i, mask, d, k)
            if path is None:
                return i
            plans[i] = path
        return plans

    def replay(pair, d, k, plans):
        for i, answer in plans.items():
            one, two, goal, q, _ = data[i]
            for j, g in enumerate(goal):
                for wrong in range(-1, d):
                    x = answer
                    safe = h = 0
                    while isinstance(x, list):
                        t, c, r, u, v = x
                        assert t in q
                        safe += r
                        x = u if (F[t][j] <= c) ^ (not r and wrong == h) else v
                        h += 1
                    assert h <= d and safe <= k
                    for available in pair:
                        t = available if x == n else x
                        assert (t in one or (t == available and t in two)) and F[t][
                            j
                        ] >= g

    result = []
    for d, k in [(4, 4), (5, 0), (5, 1), (5, 2), (5, 3)]:
        excluded = []
        winners = []
        plan = None
        for pair in pairlist:
            value = test(pair, d, k)
            if type(value) == int:
                excluded.append([*pair, value])
            else:
                replay(pair, d, k, value)
                winners.append(pair)
                if not plan:
                    plan = value
        print(name, d, k, len(winners), winners[:2], len(excluded), flush=True)
        result.append(
            dict(d=d, k=k, success=winners, first_policy=plan, excluded=excluded)
        )
    return dict(options=options, outage_symbol=n, panels=result)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for name in (334, 336, 341):
        put(ROOT / ("outage" + str(name) + ".json"), investigate(name, Z, b))
