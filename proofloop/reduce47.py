"""Simplify the frozen v47 q=1 score. Only stdlib, no new task evaluations.

The depth model counts ternary comparisons between the new value and an
allowed historical reference. Fetching an existing reference costs nothing.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
from . import exchange47 as old

EPS = 1e-9
REFS = "BALCD"
# B = best trial, A = penultimate, L = last, C = previous checkpoint,
# D = least old value which is not strictly better than L.


def compare(y, z, e):
    return int(y < z - e) - int(z < y - e)


def score(r, p):
    return p[9] + (p[0] < min(r)) + (p[1] > 0) + (p[2] > 0) + (p[3] > 0)


def local(b, a, l):
    return 1 + int(b < 0) + a + int(l > 0)


def memoized_action(y, refs, e):
    # Three comparisons in the worst case with D and min(C,L) cached.
    b, a, l, c, d = refs
    cmp = lambda z: compare(y, z, e)
    s = cmp(a)
    if s < 0:
        return False
    if s > 0:
        return cmp(b) < 0 or cmp(min(c, l)) > 0
    last = cmp(l)
    if last < 0:
        return False
    return cmp(b if last > 0 else d) < 0


def history(c, t, y, e):
    """Compute the original competition ranks first, independently of the shortcut."""

    def signs(v):
        all_values = (c, *v)
        rank = [sum(compare(z, q, e) > 0 for z in all_values) for q in all_values]
        return [a - rank[0] for a in rank[1:]]

    r = signs(t)
    assert min(r) < 0
    *aug, u = signs((*t, y))
    p = [u, u - min(aug), u - aug[-1], sum(z < u for z in aug)] + [0] * 8
    p[9] = sum(compare(y, a, e) for a in t[-2:])
    p[11] = compare(y, t[-1], e)
    s = score(r, p)
    assert (s > 2) == old.late(r, p)
    b = min(t)
    a, l = t[-2:]
    d = min(z for z in (c, *t) if compare(z, l, e) <= 0)
    refs = (b, a, l, c, d)
    result = tuple(compare(y, z, e) for z in refs)
    B, A, L, C, D = result
    assert (u < min(r)) == (B >= 0 and C > 0)
    assert (p[1] > 0) == (p[3] > 0) == (B < 0)
    assert (p[2] > 0) == (D < 0)
    miss = int(B >= 0 and C <= 0)
    bonus = int(L == 0 and D < 0)
    assert s == local(B, A, L) - miss + bonus
    assert (s > 2) == memoized_action(y, refs, e)
    if not e:
        assert s == local(B, A, L)
        # When A ties the new point, B<A<L is already in the old order.
        assert (s > 2) == (A == 0 and b < a < l or A > 0 and (b != l or L != 0))
    return result, s


def fixed(rows, allowed, action):
    for n in range(len(allowed) + 1):
        for cols in combinations(allowed, n):
            groups = defaultdict(set)
            for x, s in rows:
                groups[tuple(x[j] for j in cols)].add(s > 2 if action else s)
            if all(len(v) == 1 for v in groups.values()):
                return n
    return None


@lru_cache(None)
def depth(rows, allowed, action):
    """Minimum worst-case depth, or None if no decision tree exists."""
    if len({s > 2 if action else s for x, s in rows}) < 2:
        return 0
    bounds = []
    for j in allowed:
        blocks = defaultdict(list)
        for x, s in rows:
            blocks[x[j]].append((x, s))
        if len(blocks) < 2:
            continue
        children = [depth(frozenset(v), allowed, action) for v in blocks.values()]
        if None not in children:
            bounds.append(1 + max(children))
    return min(bounds, default=None)


def grid(e):
    groups = defaultdict(set)
    stats = Counter()
    for z in product(range(7 if e else 6), repeat=6):
        if not e and len(set(z)) != max(z) + 1:
            continue
        c, *t, y = [a * 0.75e-9 for a in z] if e else z
        if compare(min(t), c, e) != 1:
            continue
        old_order = sorted(set(z[:-1]))
        key = z[:-1] if e else tuple(old_order.index(a) for a in z[:-1])
        x, s = history(c, t, y, e)
        groups[key].add((x, s))
        simple = local(*x[:3])
        stats.update(
            states=1,
            score_errors=int(s != simple),
            decision_errors=int((s > 2) != (simple > 2)),
            false_late=int(simple > 2 >= s),
            false_read=int(s > 2 >= simple),
        )
    all_cases = frozenset().union(*groups.values())
    costs = {}
    for action in (False, True):
        for name, allowed in [("BAL", (0, 1, 2)), ("BALCD", tuple(range(5)))]:
            depths = {depth(frozenset(r), allowed, action) for r in groups.values()}
            costs[(name, "action" if action else "score")] = (
                fixed(all_cases, allowed, action),
                depth(all_cases, allowed, action),
                None if None in depths else max(depths),
            )
    print("epsilon", e, "old", len(groups), dict(stats), "costs", costs)
    if not e:
        assert stats["states"] == 3451 and not stats["score_errors"]
        assert set(costs.values()) == {(3, 3, 2)}
    else:
        assert stats["states"] == 68117
        assert costs["BAL", "action"] == (None, None, None)
        assert costs["BALCD", "action"] == costs["BALCD", "score"] == (5, 4, 3)


def examples():
    for trials, new, k in [([0, 0, 3, 3], [0, 1], 3), ([0, 1, 2, 2], [2, 3], 4)]:
        results = [
            history(1.5e-9, [z * 0.75e-9 for z in trials], u * 0.75e-9, EPS)
            for u in new
        ]
        (x, a), (y, b) = results
        assert x[:k] == y[:k] and (a > 2) != (b > 2)
        print("same_history", trials, new, results)


def check_receipts():
    # Receipts store comparisons and ranks, not the original numerical losses.
    # The best comparison is reconstructed from p[3] by the rank identity.
    assert old.run() == json.loads(
        Path(old.__file__).with_suffix(".json").read_text(encoding="utf8")
    )
    counts = defaultdict(Counter)
    for tag, batch in product(old.TAGS, "01"):
        rows = json.loads((old.ROOT / f"{tag}{batch}.json").read_text(encoding="utf8"))
        for key, group in rows.items():
            for row, arm in product(group, old.ARMS):
                record = row[arm]
                if not record["x"]:
                    continue
                p, r = record["obs"][1], record["r"]
                s = score(r, p)
                a = p[9] - p[11]
                assert a in (-1, 0, 1)
                approx = local(-int(p[3] > 0), a, p[11])
                assert (s > 2) == old.late(r, p)
                paid = int(record["id"]["real"] // 3)
                if paid:
                    assert record["id"]["real"] == 3 + 2 * (s > 2)
                counts[arm, key[-1]].update(
                    rows=1,
                    paid=paid,
                    paid_late=paid * (s > 2),
                    errors=int(approx != s),
                    flips=int((approx > 2) != (s > 2)),
                )
    total = sum(counts.values(), Counter())
    assert (total["rows"], total["paid"], total["paid_late"], total["errors"]) == (
        2885,
        1273,
        780,
        0,
    )
    print("main_native", counts["main", "0"], "all", total)


if __name__ == "__main__":
    grid(0)
    grid(EPS)
    examples()
    check_receipts()
