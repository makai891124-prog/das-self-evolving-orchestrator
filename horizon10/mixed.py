"""Mixed trusted and unreliable threshold queries. One false answer allowed among ordinary reads."""

from .robust import *


def solve39(F, goal, reads, menu):
    full = (1 << len(goal)) - 1
    hits = {}
    for t in sorted(menu):
        good = sum((v >= g) << i for i, (v, g) in enumerate(zip(F[t], goal)))
        if good:
            hits.setdefault(good, t)
    tests = {}
    for t in sorted(reads):
        for c in sorted(set(F[t]))[:-1]:
            s = sum((v <= c) << i for i, v in enumerate(F[t]))
            if (full ^ s) not in tests:
                tests.setdefault(s, (t, c))

    @lru_cache(None)
    def terminal(v):
        return next((t for q, t in hits.items() if q & v == v), None)

    @lru_cache(None)
    def honest(v, d):
        if terminal(v) is not None:
            return True
        if d == 0:
            return False
        return any(
            honest(v & s, d - 1) and honest(v & ~s, d - 1)
            for s in tests
            if v & s and v & ~s
        )

    @lru_cache(None)
    def search(u, v, d, k):
        # v contains all still possible worlds, u those with no previous error.
        end = terminal(v)
        if end is not None:
            return end
        if d == 0 or not honest(v, d) or (d > k and not honest(u, d - 1)):
            return None
        for trusted in [True] if k >= d else ([True, False] if k else [False]):
            seen = set()
            for s in sorted(
                tests, key=lambda s: abs(2 * (s & v).bit_count() - v.bit_count())
            ):
                keep = 0 if trusted else u
                x = (u & s, (v & s) | keep)
                y = (u & ~s, (v & ~s) | keep)
                if x == (u, v) or y == (u, v) or (x, y) in seen:
                    continue
                seen.update([(x, y), (y, x)])
                left = search(*x, d - 1, k - int(trusted))
                if left is None:
                    continue
                right = search(*y, d - 1, k - int(trusted))
                if right is not None:
                    return [*tests[s], int(trusted), left, right]
        return None

    def test(d, k):
        ans = search(full, full, d, k)
        if ans is not None:
            for w in range(len(goal)):
                for wrong in range(-1, d):
                    path = ans
                    safe = 0
                    i = 0
                    while isinstance(path, list):
                        t, c, r, x, y = path
                        assert t in reads
                        safe += r
                        path = x if (F[t][w] <= c) ^ (not r and wrong == i) else y
                        i += 1
                    assert (
                        i <= d and safe <= k and path in menu and F[path][w] >= goal[w]
                    )
        return ans

    return test


def mixed(name, Z, b):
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
    candidates = (1 << len(V)) - 1
    for key in prior["starts"]:
        i = int(key)
        one = links[i] | {i}
        two = one.union(*(links[t] for t in one))
        goal = tuple(map(max, zip(*(F[t] for t in one))))
        q = reads[i] | {i}
        levels = surfaces(F, goal, one, two, q)
        data[i] = one, two, goal, q, levels
        candidates &= levels[4]
    assert candidates.bit_count() == 9
    old = json.loads((ROOT / ("robust" + str(name) + ".json")).read_bytes())["terminal"]
    assert candidates >> old & 1
    catalog = [old] + [m.bit_length() - 1 for m in atoms(candidates) if m != 1 << old]
    answers = []
    # An all-world clean strategy exists at depth d-1 when k<d:
    # skip the first ordinary query, supply one fixed reply, then answer honestly.
    for k in [1, 2]:
        failures = []
        found = None
        for d in [4, 5]:
            for t in catalog:

                def needed(i):
                    return next(j for j, m in enumerate(data[i][4]) if m >> t & 1)

                paths = {}
                for i in sorted(data, key=lambda v: -needed(v)):
                    one, two, goal, q, levels = data[i]
                    menu = one | ({t} if t in two else set())
                    policy = solve39(F, goal, q, menu)(d, k)
                    if policy is None:
                        failures.append([d, t, i, needed(i)])
                        break
                    paths[i] = policy
                else:
                    found = dict(depth=d, terminal=t, policy=paths)
                    break
            if found:
                break
        if not found:
            assert len(failures) == 18
            found = dict(depth=6, terminal=old, via="robust")
        answers.append(dict(trusted=k, excluded=failures, **found))
        print(name, k, found["depth"], found["terminal"], len(failures), flush=True)
    return dict(candidates=catalog, results=answers)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for k in (334, 336, 341):
        put(ROOT / ("mixed" + str(k) + ".json"), mixed(k, Z, b))
