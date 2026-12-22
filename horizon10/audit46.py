"""Rebuild menu trees from the panels. Check a closed form for all reserves
and a conflict graph lower bound for every retained bit, without merge46."""

from .audit42 import ROOT, normalized, bundles, setup40, batch, check
from .audit43 import final_set
from itertools import combinations, product
from collections import Counter
import json

# (old history encoded as a two-bit number, r) in trial order.
CASES = ((3, 0), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (3, 1), (0, 0), (0, 1))


def lower_bounds(full):
    # Necessary and sufficient collisions to avoid, derived independently
    # from the nesting of the action sets established by verify().
    edges = {(4, 1), (4, 6), (4, 8)}
    if full:
        edges |= {(6, 1), (6, 8)}
        edges.update(product([0, 3], [2, 5, 7]))

    def partitions(code):
        return all(code[CASES[i][0]] != code[CASES[j][0]] for i, j in edges)

    classes = set()
    for code in product(range(4), repeat=4):
        if partitions(code):
            order = list(dict.fromkeys(code))
            classes.add("".join(str(order.index(v)) for v in code))

    def bound(code):
        def price(group):
            bad = [(u, v) for u, v in edges if u in group and v in group]
            if not bad:
                return 0
            # Every member must pay once. The side of each still-conflicting
            # pair must pay once more. Both fields together distinguish all.
            second = []
            for bit in (1, 2):
                field = lambda i: CASES[i][0] & bit
                charge = {field(i) for i, j in bad if field(i) == field(j)}
                second.append(sum(field(i) in charge for i in group))
            return len(group) + min(second)

        return sum(
            price(
                {i for i, (h, r) in enumerate(CASES) if (code >> h) & 1 == f and z == r}
            )
            for z, f in product(range(2), repeat=2)
        )

    return dict(
        partitions=sorted(classes),
        labels=min(len(set(p)) for p in classes),
        cost=list(map(bound, range(16))),
    )


def verify(start, levels, relaxed4, one, r):
    x = start
    strict = {e for e in levels[5] if x < e}
    prefixes = {t for t in levels[3] if x < t and any(t < m for m in levels[4])}
    (t,) = {t for t in prefixes if any(t < m < e for m in levels[4] for e in one)}
    assert sorted(t) == r["core"]
    assert not any(t < m < e for m in levels[4] for e in strict)
    # Backward enumeration. Store the extra terminals of each complete suffix.
    S = {next(iter(m - t)) for m in levels[4] if t < m}
    M = {next(iter(m - t)) for m in relaxed4 if t < m and any(m < e for e in strict)}
    assert len(S) == len(M) == 4 and S.isdisjoint(M)
    zero = {frozenset(e - t) for e in strict if t < e}
    (hub,) = set.intersection(*map(set, zero))
    leaves = M - {hub}
    assert zero == {frozenset([hub, v]) for v in leaves}
    L = {v: {next(iter(e - t - {v})) for e in one if t | {v} < e} for v in S}
    (never,) = [v for v in S if not L[v]]
    (gated,) = [v for v in S - {never} if hub not in L[v]]
    assert len(L[gated]) == 2 and L[gated] < leaves
    assert sorted(S | M) == r["index"]
    dependent = set().union(*L.values()) - S - M
    for e in strict:
        if any(len((t | {v}) - e) <= 1 for v in S):
            dependent |= e - t - S - M
    assert sorted(dependent) == r["projected_out"]

    def decode(bits):
        assert 0 <= bits < 256
        return frozenset(v for j, v in enumerate(r["index"]) if bits & (1 << j))

    recorded = {
        decode(k): (decode(a), decode(b), decode(d), labels)
        for k, a, b, d, labels, count in r["profiles"]
    }
    assert len(recorded) == len(r["profiles"])
    # Only requests missing B but intersecting A introduce a new conflict.
    for k, a, b, d, labels, count in r["profiles"]:
        assert count == 2 ** (8 - b.bit_count()) - 2 ** (8 - a.bit_count())
    actual = {}
    seen = set()
    for n in range(9):
        for extra in combinations(S | M, n):
            u = frozenset(extra)
            for spare in (set(), dependent):
                assert len(dependent) == 1
                pool = u | t | spare
                tight = [e for e in strict if e <= pool]
                d = {v for v in M & u if any(t | {v} < e for e in tight)}
                if not d:
                    assert hub not in u or not u & leaves
                    assert u not in recorded
                    continue
                assert hub in u and u & leaves and d == M & u
                a = {v for v in S & u if any(len((t | {v}) - e) <= 1 for e in tight)}
                assert a == S & u == {v for v in S & u if any(t < e for e in tight)}
                b = {v for v in S & u if L[v] & pool}
                obstruction = ({never} & u) | (
                    ({gated} & u) if not L[gated] & u else set()
                )
                assert a - b == obstruction and b <= a
                if not b:
                    assert u not in recorded
                    continue
                actual[u] = (a, b, d, 2 + int(bool(obstruction)))
                assert recorded[u] == actual[u]
                seen.add(u)
    assert seen == set(recorded)
    assert all(
        any(
            x ^ frozenset([v]) not in recorded
            or recorded[x ^ frozenset([v])] != recorded[x]
            for x in seen
        )
        for v in S | M
    )
    # Presence of 'never' can change once. 'gated' can cause at most
    # two changes, when added and when it first obtains a companion.
    chain = [frozenset(p) - t for p in r["chain"]]
    assert all(sorted(u | t) == p for u, p in zip(chain, r["chain"]))
    assert all(u < v and len(v - u) == 1 for u, v in zip(chain, chain[1:]))
    assert r["changes"] == 3 and [actual[v][-1] for v in chain] == [2, 3, 2, 3]
    counts = Counter((len(u) + 3, labels) for u, (*_, labels) in actual.items())
    cap = [
        max(
            min(len(b), len(d)) for u, (a, b, d, _) in actual.items() if len(u) + 3 == n
        )
        for n in range(6, 12)
    ]
    summary = [(counts[n, 2], counts[n, 3]) for n in range(6, 12)]
    assert summary == [(8, 0), (16, 10), (14, 19), (6, 15), (1, 6), (0, 1)] and cap == [
        1,
        2,
        2,
        3,
        3,
        3,
    ]
    print(
        sorted(x),
        "hub",
        hub,
        "conditional",
        gated,
        sorted(L[gated]),
        "never",
        never,
        summary,
        cap,
        flush=True,
    )


def main():
    data46 = json.loads((ROOT / "merge46.json").read_bytes())
    old = json.loads((ROOT / "catalog42.json").read_bytes())
    single = lower_bounds(False)
    richer = lower_bounds(True)
    assert data46["memory"] == {
        "2": dict(one=single, all=single),
        "3": dict(one=single, all=richer),
    }
    pairs = list(zip(single["cost"], richer["cost"]))
    assert min(x for x, y in pairs) == 0 and min(y for x, y in pairs) == 3
    frontier = {
        p
        for p in pairs
        if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in pairs)
    }
    assert frontier == {(0, 7), (2, 5), (3, 3)}
    assert [
        (c, max(x, y - 3)) for c, (x, y) in enumerate(pairs) if max(x, y - 3) <= 2
    ] == [(1, 2), (14, 2)]
    assert data46["minimax"] == dict(regret=2, codes=[1, 14])
    # Supporting line for arbitrary mixtures of the encoders.
    assert all(4 * x + 3 * (y - 3) >= 12 for x, y in pairs)
    a, b = normalized()
    Z = bundles(a)
    assert set(data46["panels"]) == {"334", "336", "341"}
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        layers = check(F, data, old[str(name)])
        one = final_set(F, data)
        possible = {e - {i} for e in layers[5] for i in e}
        relaxed4 = batch(F, data, list(possible), 3)
        starts = [
            x
            for x in layers[2]
            if all(any(x < m for m in layers[k]) for k in (3, 4, 5))
            and not any(
                x < t < m < e for t, m, e in product(layers[3], layers[4], layers[5])
            )
        ]
        r = data46["panels"][str(name)]
        assert len(starts) == 3 and sorted(r["starts"]) == sorted(map(sorted, starts))
        for x in starts:
            verify(x, layers, relaxed4, one, r)
    print("all reserves, projections, reversals and code bounds verified")


if __name__ == "__main__":
    main()
