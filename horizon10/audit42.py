"""Independent exhaustive check via a relaxed covering problem, plus direct tests of every catalogue."""

from .outage import setup40, normalized, bundles, ROOT
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json


def readrow(F, row):
    one, two, goal, q, levels = row
    worlds = frozenset(range(len(goal)))
    valid = [frozenset(t for t in two if F[t][j] >= g) for j, g in enumerate(goal)]
    questions = {
        frozenset(j for j, v in enumerate(F[t]) if v <= c) for t in q for c in F[t]
    }

    @lru_cache(None)
    def common(S):
        return frozenset.intersection(*(valid[j] for j in S))

    @lru_cache(None)
    def split(S):
        first = min(S)
        cuts = {A & S if first in A else S - A for A in questions} - {S}
        return [(A, S - A) for A in cuts]

    def examine(d, leaf, union, both, all_ok):
        @lru_cache(None)
        def dp(S, h):
            fits = common(S)
            if one.intersection(fits):
                return all_ok
            branches = [leaf(fits)]
            if h:
                for A, B in split(S):
                    a, b = dp(A, h - 1), dp(B, h - 1)
                    if a is all_ok and b is all_ok:
                        return all_ok
                    branches.append(both(a, b))
            return union(branches)

        result = dp(worlds, d)
        dp.cache_clear()
        return result

    return examine


def bounds(F, data, d):
    clauses = []
    for i, row in data.items():
        f = readrow(F, row)
        level = f(
            d,
            lambda s: s,
            lambda v: None if None in v else frozenset.union(*v),
            lambda a, b: min(
                (x for x in [a, b] if x is not None), key=len, default=None
            ),
            None,
        )
        if level is not None:
            clauses.append(level)
    return sorted(clauses, key=len)


def candidates(F, data, d, k):
    """Every successful menu covers each fixed adversarial row at least twice."""
    req = bounds(F, data, d)
    possible = set()

    @lru_cache(None)
    def visit(chosen):
        for mask in req:
            need = 2 - len(chosen & mask)
            if need > 0:
                if need + len(chosen) <= k:
                    for additions in combinations(sorted(mask - chosen), need):
                        visit(chosen.union(additions))
                return
        # For these panels double coverage alone excludes every smaller size.
        assert len(chosen) == k
        possible.add(chosen)

    visit(frozenset())
    return list(possible)


def batch(F, data, records, d):
    # Each bit means that at least one strategy exists for that specific catalogue.
    all_ok = (1 << len(records)) - 1

    @lru_cache(None)
    def candidate(fits):
        return sum((len(S & fits) >= 2) << i for i, S in enumerate(records))

    def union(xs):
        out = 0
        for x in xs:
            out |= x
        return all_ok if out == all_ok else out

    result = all_ok
    for row in data.values():
        result &= readrow(F, row)(d, candidate, union, int.__and__, all_ok)
    return {S for i, S in enumerate(records) if result >> i & 1}


def check(F, data, entry):
    layers = {}
    for k, d in [(2, 4), (3, 3), (4, 2), (5, 0)]:
        rows = entry["catalogues"][str(k)]
        records = [frozenset(row) for row in rows]
        assert len(set(records)) == len(records) > 0
        assert all(
            len(C) == k and sorted(C) == raw and 0 <= min(C) and max(C) < len(F)
            for C, raw in zip(records, rows)
        )
        candidates0 = candidates(F, data, d, k)
        assert batch(F, data, candidates0, d) == set(records)
        print(k, d, "verified", len(records), "of", len(candidates0), flush=True)
        layers[k] = records
    return layers


def history(F, data, entry, tiers, slack):
    from heapq import heappush, heappop
    from itertools import permutations

    # Shortest paths from the last stage backwards. An edge charges the discarded old items.
    q = []
    dist = {}
    for z in tiers[5]:
        heappush(q, (0, tuple(sorted(z))))
    while q:
        v, key = heappop(q)
        x = frozenset(key)
        if x in dist:
            continue
        dist[x] = v
        for w in tiers.get(len(x) - 1, []):
            if w not in dist:
                heappush(q, (v + len(w - x), tuple(sorted(w))))
    # Independently enumerate backwards via permutations of each final catalogue.
    paths = []
    possible4 = set()
    for e in tiers[5]:
        for s in combinations(e, 4):
            possible4.add(frozenset(s))
    three = batch(F, data, list(possible4), 3)
    profiles = {x: [] for x in tiers[2]}
    for e in tiers[5]:
        for a, b, c, v, w in permutations(e):
            if a > b:
                continue
            u = frozenset([a, b])
            t = u | {c}
            m = t | {v}
            d = 2 if m in tiers[4] else (3 if m in three else 4)
            h = 3 if t in tiers[3] else 4
            if u in profiles:
                profiles[u].append((h + d - 5, (h, d), sorted(t), sorted(m), sorted(e)))
            if d == 2 and h == 3 and u in profiles:
                paths.append([sorted(u), sorted(t), sorted(m), sorted(e)])
    assert sorted(entry["nested"]) == sorted(paths)
    assert len(slack) == len(tiers[2])
    for r, x in zip(slack, tiers[2]):
        p = profiles[x]
        assert r["start"] == sorted(x)
        assert r["counts"] == Counter(f"{a}_{b}" for _, (a, b), *rest in p)
        assert r["minimum"] == (min(p)[0] if p else None)
        assert r["example"] == (list(min(p)[2:]) if p else [])
    # Enumerate every nested suffix of sizes 3, 4 and 5 as subsets of the final menu.
    suffixes = []
    for e in tiers[5]:
        for x in e:
            u = e - {x}
            if u in tiers[4]:
                for y in u:
                    if u - {y} in tiers[3]:
                        suffixes.append((u - {y}, u, e))
    for k in [2, 3, 4]:
        rows = entry["retention"][str(k)]
        assert len(rows) == len(tiers[k])
        for r, x in zip(rows, tiers[k]):
            assert sorted(x) == r["slots"]
            assert r["minimum_change"] == min(len(x - y) for y in tiers[k + 1])
            assert r["total_change"] == dist[x]
            assert r["options"] == sum(x < y for y in tiers[k + 1])
            if k == 2:
                count = sum(x < t for t, m, e in suffixes)
            elif k == 3:
                count = sum(x == t for t, m, e in suffixes)
            else:
                count = r["options"]
            assert r["complete"] == count
    dead = []
    for x in tiers[2]:
        levels = {str(k): [sorted(y) for y in tiers[k] if x < y] for k in [3, 4, 5]}
        if all(levels.values()) and dist[x]:
            links = [
                [t, m] for t in levels["3"] for m in levels["4"] if set(t) < set(m)
            ]
            dead.append(dict(start=sorted(x), extensions=levels, first_links=links))
    assert entry["incompatible"] == dead
    print("change costs, paths and slack confirmed", flush=True)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    receipt = json.loads((ROOT / "catalog42.json").read_bytes())
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        layers = check(F, data, receipt[str(name)])
        slack = json.loads((ROOT / "slack42.json").read_bytes())
        history(F, data, receipt[str(name)], layers, slack[str(name)])
