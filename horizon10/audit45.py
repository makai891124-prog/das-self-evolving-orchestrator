"""Independent lower bounds from two indistinguishable pairs and exact replay of archive receipts."""

from .audit42 import ROOT, normalized, bundles, setup40, check, batch
from .audit43 import final_set
from collections import defaultdict
from itertools import combinations, product
import json

# (grant, a, b, r), manually enumerate the 3 by 3 experiment in window44 order.
W = [
    ("E", 1, 1, 0),
    ("M", 0, 0, 1),
    ("L", 0, 0, 0),
    ("E", 0, 1, 0),
    ("M", 1, 0, 1),
    ("L", 1, 0, 0),
    ("E", 1, 1, 1),
    ("M", 0, 0, 0),
    ("L", 0, 0, 1),
]
HOLD = {2, 4, 5, 8}


def letter(code, j):
    return (code >> (W[j][1] * 2 + W[j][2])) & 1


def cost_bound(code, early, bundle):
    # With the same required third menu, M3 may not share a fourth menu
    # with L4 (state 00) or E4 (state 11). Both have r=1 as well.
    target = letter(code, 4)
    blockers = [j for j in (6, 8) if letter(code, j) == target]
    if not blockers:
        return 0
    charged = [i for i in range(9) if letter(code, i) == target and (early or W[i][3])]
    n = len(charged)
    if len(blockers) == 1 or bundle:
        return n
    # Neither raw field by itself separates both conflicts. The side containing
    # M3 must also pay the second access. Take the better of the two orders.
    return n + min(sum(W[i][f] == W[4][f] for i in charged) for f in (1, 2))


def split(group, key):
    rows = defaultdict(set)
    for i in group:
        rows[key(i)].add(i)
    return {frozenset(x) for x in rows.values()}


def audit_path(
    case,
    start,
    tiers,
    loose4,
    loose5,
    expected,
    group,
    view,
    forced,
    early=False,
    bundle=False,
    partial=False,
):
    pool = frozenset(case["pool"])
    actions = {}
    assignment = {}

    def run(parts, labels, prior):
        actual = {frozenset(p["cases"]) for p in parts}
        assert len(parts) == len(actual) and labels == actual
        cost = 0
        for p in parts:
            events = p["cases"]
            assert len(events) == len(set(events))
            if "read" in p:
                assert not partial
                field = p["read"]
                assert field in (("ab",) if bundle else ("a", "b"))
                key = lambda i: tuple(W[i][1 if v == "a" else 2] for v in field)
                cost += len(events) + run(p["then"], split(events, key), prior)
            elif "current" in p:
                assert prior and not partial
                cost += run(p["current"], split(events, lambda i: W[i][3]), False)
            else:
                assert not prior
                t, m = frozenset(p["third"]), frozenset(p["fourth"])
                assert len(t) == 3 and len(m) == 4 and start < t < m <= pool
                assert forced is None or t == forced
                for i in events:
                    grant, a, b, r = W[i]
                    assert actions.setdefault(a, t) == t
                    assert i not in assignment
                    assert grant == "E" or t in tiers[3]
                    assert m in (loose4 if grant == "M" else tiers[4])
                    e = frozenset(p["final"][grant])
                    assert start < e <= pool and len(e) == 5
                    assert e in (loose5 if grant == "L" else tiers[5])
                    assert len(m - e) <= 1
                    assignment[i] = m < e
        return cost

    if partial:
        by = {i: frozenset(p["third"]) for p in case["policy"] for i in p["cases"]}
        test = lambda j: (by[j], letter(view, j), W[j][3])
    else:
        test = lambda j: (letter(view, j), None if early else W[j][3])
    cost = run(group, split(range(9), test), early)
    assert set(assignment) == set(range(9))
    assert expected <= {i for i, saved in assignment.items() if saved}
    return cost


def bounds(entry, levels, one, loose):
    start = frozenset(entry["start"])
    tiers = {k: {v for v in levels[k] if start < v} for k in [3, 4, 5]}
    assert not any(t < m < e for t, m, e in product(tiers[3], tiers[4], tiers[5]))
    assert min(len(t | m | e) for t, m, e in product(tiers[3], tiers[4], tiers[5])) == 6
    # Reverse enumerate strict third prefixes of full M and L continuations.
    possible = {t for m in tiers[4] for t in tiers[3] if t < m}
    assert set(map(frozenset, entry["thirds"])) == possible
    prefixes = {
        t: {e for e in one if any(t < m < e for m in tiers[4])} for t in possible
    }
    protectL = {t for t in prefixes if prefixes[t]}
    third = frozenset(entry["forced"])
    assert protectL == {third}
    keepM = {
        t: {e for e in tiers[5] if any(t < e - {v} and e - {v} in loose for v in e)}
        for t in possible
    }
    assert {t for t in keepM if keepM[t]} == {third}
    assert len(entry["readout"]) == 16 and len(set(entry["pool"])) == 6
    for c, row in enumerate(entry["readout"]):
        assert c == row["code"]
        for early, bundle in product((False, True), repeat=2):
            rec = row[
                ("joint" if bundle else "separate") + ("_prefetch" if early else "")
            ]
            value = audit_path(
                entry,
                start,
                tiers,
                loose,
                one,
                HOLD,
                rec["steps"],
                c,
                third,
                early,
                bundle,
            )
            assert value == rec["cost"] == cost_bound(c, early, bundle)
    # M3 and E4 have the same a and r. To protect M3 without rereads,
    # the receipt b is necessary for any scheme keeping only raw fields.
    # M3 and L4 also have the same b and r, so the third action must
    # distinguish a, and L0/L4 would then have an impossible prefix.
    alt = possible - {third}
    assert len(entry["partial"]) == 8
    for i, p in enumerate(entry["partial"]):
        expected = {4} | {j for k, j in enumerate((2, 5, 8)) if i >> k & 1}
        assert expected == set(p["protect"])
        assert p["first"] is None and p["only_action"] is None
        r = p["receipt"]
        if not alt or {2, 8} & expected:
            assert r is None
            continue
        value = audit_path(
            r, start, tiers, loose, one, expected, r["policy"], 10, None, partial=True
        )
        assert value == 0
        # The pool contains the other prefix and the M3 end. If L3 must
        # also be protected it must contain one of the L3 end sets as well.
        low = min(
            len(t | m | l)
            for t, m, l in product(
                alt, keepM[third], prefixes[third] if 5 in expected else [set()]
            )
        )
        assert r["size"] == len(set(r["pool"])) == max(6, low)
    print(
        entry["start"], "verified all cost bounds and partial substitutions", flush=True
    )


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    a42 = json.loads((ROOT / "catalog42.json").read_bytes())
    rows = json.loads((ROOT / "memory45.json").read_bytes())
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        levels = check(F, data, a42[str(name)])
        one = final_set(F, data)
        subset = {e - {v} for e in levels[5] for v in e}
        loose = batch(F, data, list(subset), 3) | set(levels[4])
        samples = rows[str(name)]
        starts = {
            x
            for x in levels[2]
            if all(any(x < t for t in levels[k]) for k in (3, 4, 5))
            and not any(
                x < t < m < e for t, m, e in product(levels[3], levels[4], levels[5])
            )
        }
        assert len(starts) == len(samples) == 3 and starts == {
            frozenset(s["start"]) for s in samples
        }
        for entry in samples:
            bounds(entry, levels, one, loose)
