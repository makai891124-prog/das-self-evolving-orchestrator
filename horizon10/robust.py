"""What if one threshold answer may be wrong? Optimize over adaptive questions with a shared extra action."""

from .shared import *
from .inputs37 import normalized


def tree(F, goal, reads, menu, errors, limit=9):
    full = (1 << len(goal)) - 1
    hit = {}
    for t in sorted(menu):
        z = sum((u >= v) << j for j, (u, v) in enumerate(zip(F[t], goal)))
        if z == full:
            return dict(depth=0, policy=t, questions=0)
        if z:
            hit.setdefault(z, t)
    choices = {}
    for t in sorted(reads):
        for c in sorted(set(F[t]))[:-1]:
            s = sum((v <= c) << j for j, v in enumerate(F[t]))
            if (full ^ s) not in choices:
                choices.setdefault(s, (t, c))

    @lru_cache(None)
    def leaf(x):
        return next((v for m, v in hit.items() if m & x == x), None)

    @lru_cache(None)
    def search(a, b, d):
        v = leaf(a | b)
        if v is not None:
            return v
        if d == 0:
            return None
        distinct = set()
        for s in sorted(
            choices,
            key=lambda s: abs(2 * (s & (a | b)).bit_count() - (a | b).bit_count()),
        ):
            x = (a & s, (b & s) | ((a & ~s) if errors else 0))
            y = (a & ~s, (b & ~s) | ((a & s) if errors else 0))
            if x == (a, b) or y == (a, b) or x in distinct or y in distinct:
                continue
            distinct.update((x, y))
            u = search(*x, d - 1)
            if u is None:
                continue
            v = search(*y, d - 1)
            if v is not None:
                return [*choices[s], u, v]
        return None

    for d in range(limit + 1):
        t = search(full, 0, d)
        if t is not None:
            cost = search.cache_info().currsize
            search.cache_clear()
            leaf.cache_clear()
            return dict(depth=d, policy=t, questions=len(choices), states=cost)
    search.cache_clear()
    leaf.cache_clear()
    return None


def mistakes(F, goal, policy, menu):
    fail = []
    for k in range(len(goal)):
        for inversion in range(-1, policy["depth"]):
            t = policy["policy"]
            j = 0
            while isinstance(t, list):
                query, c, u, v = t
                choose = (F[query][k] <= c) ^ (inversion == j)
                t = u if choose else v
                j += 1
            assert t in menu
            if F[t][k] < goal[k]:
                assert inversion >= 0
                fail.append([k, inversion, t])
    return fail


def panel38(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    prior = json.loads((ROOT / ("shared" + str(name) + ".json")).read_bytes())
    W = prior["worlds"]
    U = totals(V, b)
    F = []
    for k in W:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    first = prior["levels"][0]
    terminal = first["terminal"]
    assert terminal == prior["levels"][3]["terminal"]
    rows = {}
    for i in first["failures"]:
        one = links[i] | {i}
        two = one.union(*(links[t] for t in one))
        menu = one | ({terminal} if terminal in two else set())
        goal = tuple(map(max, zip(*(F[t] for t in one))))
        q = reads[i] | {i}
        clean = tree(F, goal, q, menu, False)
        robust = tree(F, goal, q, menu, True)
        assert not mistakes(F, goal, robust, menu)
        assert 0 < clean["depth"] <= 3 and robust["depth"] <= 3 * clean["depth"]
        fail = mistakes(F, goal, clean, menu)
        rows[i] = dict(clean=clean, robust=robust, failures=fail)
        print(
            name,
            i,
            clean["depth"],
            robust["depth"],
            len(fail),
            robust["states"],
            flush=True,
        )
    return dict(terminal=terminal, already_constant=first["one_shared"], rows=rows)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for k in (334, 336, 341):
        put(ROOT / ("robust" + str(k) + ".json"), panel38(k, Z, b))
