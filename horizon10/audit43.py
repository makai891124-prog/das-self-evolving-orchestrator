"""Independent whole-set check of one-read menus, information partitions and recourse."""

from .audit42 import ROOT, normalized, bundles, setup40, check, batch, bounds
from .verify41 import plans
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json


def final_set(F, data):
    # A relaxation by adversarial answer branches gives small covers. A 4-item cover
    # need not solve the original problem. Exhaust its possible fifth items too.
    clauses = bounds(F, data, 1)
    seeds = set()

    @lru_cache(None)
    def extend(C):
        for clause in clauses:
            need = 2 - len(C & clause)
            if need > 0:
                if need + len(C) <= 5:
                    for add in combinations(sorted(clause - C), need):
                        extend(C.union(add))
                return
        assert len(C) in (4, 5)
        seeds.add(C)

    extend(frozenset())
    # A plan is a conjunction of leaf conditions, each met by a pair in the menu.
    families = [plans(F, data, i, 1) for i in data]
    universal = (1 << len(F)) - 1

    def valid(C):
        return all(
            any(all((C & m).bit_count() >= 2 for m in plan) for plan in row)
            for row in families
        )

    def fifth(C):
        viable = universal
        for row in families:
            alternatives = 0
            for plan in row:
                allowed = universal
                for m in plan:
                    count = (C & m).bit_count()
                    if not count:
                        allowed = 0
                        break
                    if count == 1:
                        allowed &= m
                alternatives |= allowed
            viable &= alternatives
        return viable & ~C

    exact = set()
    for S in seeds:
        C = sum(1 << v for v in S)
        if len(S) == 5:
            if valid(C):
                exact.add(S)
        else:
            assert not valid(C)
            choices = fifth(C)
            while choices:
                v = choices.bit_length() - 1
                exact.add(S | {v})
                choices ^= 1 << v
    print(
        "one-read cover sizes",
        Counter(map(len, seeds)),
        "exact",
        len(exact),
        flush=True,
    )
    return exact


def sequences(F, data, tiers, final):
    moves = {x: [set(), set(), set()] for x in tiers[2]}
    four = {e - {i} for e in tiers[5] for i in e}
    allowed4 = batch(F, data, list(four), 3)
    for e in final:
        for a, b, c, d, v in permutations(e):
            x = frozenset([a, b])
            if a > b or x not in moves:
                continue
            t = x | {c}
            m = e - {v}
            path = (t, m, e)
            depths = (
                3 if t in tiers[3] else 4,
                2 if m in tiers[4] else 3 if m in allowed4 else 4,
                0 if e in tiers[5] else 1,
            )
            for j, budget in enumerate(((4, 2, 0), (3, 3, 0), (3, 2, 1))):
                if all(h <= limit for h, limit in zip(depths, budget)):
                    moves[x][j].add(path)
    return moves


def compatible(policies, partitions):
    # Non-anticipation at each stage: identical available messages require identical menus.
    return all(
        labels[a] != labels[b] or policies[a][k] == policies[b][k]
        for k, labels in enumerate(partitions)
        for a, b in combinations(range(3), 2)
    )


def size(routes):
    return len(frozenset.union(*(C for p in routes for C in p)))


def verify_policies(case, rows):
    zero = "000"
    now = "011"
    full = "012"
    clocks = {
        "advance": [[full] * 3],
        "now": [[now, full, full]],
        "after": [[zero, now, full]],
        "none": [[zero] * 3],
        "before_four": [[zero, full, full]],
        "one_bit": [[m] * 3 for m in ["001", "010", "011"]],
    }
    choices = {key: set() for key in clocks}
    for routes in product(*rows):
        for key, patterns in clocks.items():
            if any(compatible(routes, p) for p in patterns):
                choices[key].add(routes)
    assert {k: Counter(str(size(p)) for p in v) for k, v in choices.items()} == case[
        "hist"
    ]
    seq = tuple(tuple(map(frozenset, p)) for p in case["witness"])
    if choices["now"]:
        assert seq in choices["now"]
        assert size(seq) == min(map(size, choices["now"]))
    else:
        assert not seq


def verify_fixed(x, case, tiers):
    layers = [[y for y in tiers[k] if x <= y] for k in (3, 4, 5)]
    assert [len(y) for y in layers] == case["tier_sizes"]
    records = Counter()
    for e in layers[2]:
        for m in layers[1]:
            for t in layers[0]:
                records[f"{len(m-t)-1}_{len(e-m)-1}_{len(e|m|t)}"] += 1
    assert records == case["counts"]
    if records:
        low = min(int(key.split("_")[2]) for key in records)
        assert low == case["support"]
        witness = list(map(frozenset, case["witness"]))
        assert all(C in family for C, family in zip(witness, layers, strict=True))
        assert len(frozenset.union(*witness)) == low
        assert sum(len(a - b) for a, b in zip(witness, witness[1:])) <= 1
    else:
        assert case["support"] is None and case["witness"] == []


def information_lower_bound(rows, case):
    """A short obstruction to a smaller pool or one-bit disclosure."""
    E, M, L = rows
    if not (E and M and L) or case["fixed"]["support"] != 6:
        return False
    assert [len(E), len(M), len(L)] == [16, 6, 6]
    early = frozenset.union(*(p[-1] for p in E))
    assert min(len(p[1] - early) for p in L) == 2
    common = {p[0] for p in M | L}
    assert len(common) == 1 and common.isdisjoint(p[0] for p in E)
    assert not {p[1] for p in M}.intersection(p[1] for p in L)
    # Strengthen one_bit: also reveal past grant usage after each deployment.
    # In each pattern the first bit is available immediately. The second stage
    # additionally knows if E held, and the last knows the whole schedule.
    for bit in ("001", "010", "011"):
        labels = [(bit[j], j == 0) for j in range(3)]
        clock = (bit, labels, "012")
        assert not any(compatible(r, clock) for r in product(E, M, L))
    return True


def audit(F, data, prior, record):
    tiers = check(F, data, prior)
    exact = final_set(F, data)
    assert len(exact) == len(record["one_read"]) and exact == set(
        map(frozenset, record["one_read"])
    )
    moves = sequences(F, data, tiers, exact)
    assert len(record["starts"]) == len(moves)
    tight = []
    for entry in record["starts"]:
        x = frozenset(entry["initial"])
        rows = moves.pop(x)
        assert all(
            len(ps) == len(table) and {tuple(map(frozenset, p)) for p in ps} == table
            for ps, table in zip(entry["paths"], rows, strict=True)
        )
        verify_policies(entry["policies"], rows)
        verify_fixed(x, entry["fixed"], tiers)
        if information_lower_bound(rows, entry):
            tight.append(entry["initial"])
    assert len(tight) == 1
    print("separate resource lower bound", tight, flush=True)
    assert not moves
    print("All disclosure policies and support bounds confirmed.", flush=True)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    archived = json.loads((ROOT / "catalog42.json").read_bytes())
    receipt = json.loads((ROOT / "notice43.json").read_bytes())
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        audit(F, data, archived[str(name)], receipt[str(name)])
