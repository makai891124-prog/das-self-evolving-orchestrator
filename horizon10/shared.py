"""Exact tradeoff for one shared extra terminal and a bounded number of binary reads."""

from .radius import *


def surfaces(F, goal, one, two, reads):
    # Bit t means that one globally chosen extra catalog entry t would suffice.
    # Old actions are always available, t can only be used when reachable in two moves.
    all_options = (1 << len(F)) - 1
    hits = [0] * len(goal)
    old = sum(1 << t for t in one)
    for t in two:
        b = 1 << t
        for j, (a, g) in enumerate(zip(F[t], goal)):
            if a >= g:
                hits[j] |= b
    partitions = set()
    for t in reads:
        for c in sorted(set(F[t]))[:-1]:
            partitions.add(sum(1 << i for i, v in enumerate(F[t]) if v <= c))

    @lru_cache(None)
    def dp(m, d):
        common = all_options
        for bit in atoms(m):
            common &= hits[bit.bit_length() - 1]
        if common & old:
            return all_options
        if not d:
            return common
        available = common
        seen = set()
        for s in partitions:
            left = m & s
            right = m ^ left
            if not left or not right or left in seen:
                continue
            seen.update((left, right))
            available |= dp(left, d - 1) & dp(right, d - 1)
            if available == all_options:
                break
        return available

    levels = [dp((1 << len(goal)) - 1, d) for d in range(5)]
    assert all(x & y == x for x, y in zip(levels, levels[1:]))
    dp.cache_clear()
    return levels


def analyze37(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    prior = json.loads((ROOT / ("radius" + str(name) + ".json")).read_bytes())
    W = prior["worlds"]
    U = totals(V, b)
    F = []
    for k in W:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    data = {}
    for key, row in prior["starts"].items():
        i = int(key)
        one = links[i] | {i}
        two = one.union(*(links[t] for t in one))
        goal = tuple(map(max, zip(*(F[t] for t in one))))
        local = reads[i] | {i}
        levels = surfaces(F, goal, one, two, local)
        assert levels[0].bit_count() == row["data"]["all"]["longer"]["constant"]
        data[i] = (
            goal,
            one,
            two,
            local,
            levels,
            row["data"]["all"]["original"]["depth"],
        )
    log = []
    for d in range(5):
        covers = [0] * len(V)
        baseline = 0
        for i, (_, _, _, _, levels, depth) in data.items():
            baseline += int(0 <= depth <= d)
            # Use fixed-length little-endian bytes for scanning a dense set.
            options = levels[d].to_bytes((len(V) + 7) // 8, "little")
            for t in range(len(V)):
                covers[t] += (options[t // 8] >> (t % 8)) & 1
        best = max(covers)
        t = covers.index(best)
        witnesses = {}
        failures = []
        usage = Counter()
        for i, (goal, one, two, local, levels, depth) in data.items():
            pool = one | ({t} if t in two else set())
            ans = trade(F, goal, range(len(W)), local, pool)
            success = 0 <= ans["depth"] <= d
            if success != bool(levels[d] >> t & 1):
                raise ValueError("decision mismatch")
            if success:
                if not (0 <= depth <= d):
                    assert t in two and t not in one
                    ans["via"] = min(one & links[t])
                    witnesses[i] = ans
                usage[ans["depth"]] += 1
            else:
                failures.append(i)
        assert len(witnesses) + baseline == best and len(data) - len(failures) == best
        row = dict(
            depth=d,
            original=baseline,
            one_shared=best,
            optimal_count=covers.count(best),
            terminal=t,
            two_shared=len(data),
            failures=failures,
            witnesses=witnesses,
            used=usage,
        )
        log.append(row)
    assert log[0]["one_shared"] == prior["catalogs"]["all_longer"]["best_single"]
    assert prior["catalogs"]["all_longer"]["n"] == 2
    print(
        name,
        [
            (r["original"], r["one_shared"], r["terminal"], r["optimal_count"])
            for r in log
        ],
        flush=True,
    )
    return dict(worlds=W, levels=log)


if __name__ == "__main__":
    from .inputs37 import normalized

    a, b = normalized()
    if len(sys.argv) > 1:
        assert (a, b) == seed(Path(sys.argv[1]))[:2]
    Z = bundles(a)
    for name in (334, 336, 341):
        put(ROOT / ("shared" + str(name) + ".json"), analyze37(name, Z, b))
