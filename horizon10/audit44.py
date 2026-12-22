"""Check window44 by joining independently constructed path sets, starting at the last action."""

from .audit42 import normalized, bundles, ROOT, setup40, batch
from collections import defaultdict
from itertools import combinations, product
import json

CLOCKS = (
    "blind",
    "receipts",
    "first",
    "second",
    "timely",
    "advance",
    "one",
    "erased",
    "two",
)
GRANTS = ("E", "M", "L")
TIMES = {"early": {4}, "late": {5}, "flex": {4, 5}}


def observe(clock, buy=0):
    errors = (
        ("", "3", "4", "34")
        if clock == "two"
        else ("", "3", "4") if clock in ("one", "erased") else ("",)
    )
    views = []
    charged = 0
    for error in errors:
        for g in GRANTS:
            key = g == "E"
            if clock == "blind":
                h = ["", "", ""]
            elif clock == "advance":
                h = [g, g, g]
            elif clock in ("first", "second", "receipts", "timely"):
                h = [
                    key if clock in ("first", "timely") else "",
                    g if clock in ("second", "timely") else key,
                    g,
                ]
            else:
                a = int(("3" in error) != key) if clock != "erased" else 0
                b = int(("4" in error) != (g == "M"))
                paid = not key and buy >> (2 * a + b) & 1
                if paid:
                    charged |= 1 << len(views)
                h = [a, (key, b, g if paid else ""), g]
            views.append(tuple(h))
    return views, charged


def reserve_sets(start, strict):
    # The late grant must supply strict stages 3 and 4. E must supply strict stage 5.
    threes = [t for t in strict[3] if start <= t]
    fours = [m for m in strict[4] if start <= m]
    fives = [e for e in strict[5] if start <= e]
    pools = set()
    for e in fives:
        for m in fours:
            if len(e | m) > 6:
                continue
            for t in threes:
                p = t | m | e
                assert len(p) >= 6
                if len(p) == 6:
                    pools.add(p)
    return pools


def possible(start, pool, strict, permissive4, permissive5):
    res = {name: [set(), set(), set()] for name in TIMES}
    menus = [
        [pool - frozenset(v) for v in combinations(pool - start, 6 - j)]
        for j in (3, 4, 5)
    ]
    for t, m, e in product(*menus):
        n = len(t - m) + len(m - e)
        if n > 1:
            continue
        k = 4 if t - m else 5 if m - e else None
        for name, times in TIMES.items():
            if k and k not in times:
                continue
            flags = (
                m in strict[4] and e in strict[5],
                t in strict[3] and m in permissive4 and e in strict[5],
                t in strict[3] and m in strict[4] and e in permissive5,
            )
            for j, ok in enumerate(flags):
                if ok:
                    res[name][j].add((t, m, e))
    return res


def join(rows, views, bind_first=False):
    # For each complete information history, intersect feasible path relations.
    # Project away the last decision, joining siblings on their shared earlier actions.
    same = defaultdict(list)
    for j, key in enumerate(views):
        same[key].append(j)
    chart = {}
    for key, group in same.items():
        seq = set.intersection(*(rows[j % 3] for j in group))
        if bind_first:
            seq = {p for p in seq if p[0] == key[0]}
        if not seq:
            return set()
        tags = sum(1 << i for i in group)
        chart[key] = {(p, tags if not (p[0] < p[1] < p[2]) else 0) for p in seq}
    for step in (2, 1, 0):
        siblings = {}
        for key, table in chart.items():
            part = defaultdict(set)
            for p, b in table:
                part[p[:step]].add(b)
            prefix = key[:step]
            if prefix in siblings:
                existing = siblings[prefix]
                part = {
                    p: {u | v for u in existing[p] for v in part[p]}
                    for p in part.keys() & existing.keys()
                }
            if not part:
                return set()
            siblings[prefix] = part
        chart = {
            key: {(p, b) for p, bits in part.items() for b in bits}
            for key, part in siblings.items()
        }
    return {b for p, b in chart[()]}


def lower(found):
    minima = []
    for m in sorted(found):
        if all(y & m != y for y in minima):
            minima.append(m)
    return minima


def witness(entry, routes, views):
    paths = [tuple(map(frozenset, p)) for p in entry["paths"]]
    assert len(paths) == len(views)
    bits = 0
    for j, (p, v) in enumerate(zip(paths, views)):
        assert p in routes[j % 3]
        if p[0] - p[1] or p[1] - p[2]:
            bits |= 1 << j
        for i in range(j):
            for k in (1, 2, 3):
                if v[:k] == views[i][:k]:
                    assert p[:k] == paths[i][:k]
    assert bits == entry["bits"]


def footprint(entry, tables):
    """Allow reading the first message at stage 3, then erase it but not its action."""
    views, _ = observe("one")
    lost = set()
    encoded = {}
    for pool, catalogue in tables.items():
        rows = catalogue["late"]
        starts = set.intersection(*({p[0] for p in paths} for paths in rows))
        # Both possible first announcements occur under all three schedules.
        for pair in product(starts, repeat=2):
            compressed = [(pair[bit], later, grant) for bit, later, grant in views]
            masks = join(rows, compressed, bind_first=True)
            if pair[0] == pair[1]:
                lost.update(masks)
            else:
                for b in masks:
                    encoded.setdefault(b, []).append(
                        (sorted(pool), sorted(pair[0]), sorted(pair[1]))
                    )
    assert sorted(lost) == entry["tests"]["erased_late"]["all"]
    assert lower(lost) == [219]
    if not encoded:
        return False
    assert lower(encoded) == [495] and lower(lost | set(encoded)) == [219, 495]
    print("first action retains the bit", entry["start"], min(encoded[495]), flush=True)
    return True


def inspect(entry, tables):
    assert len(tables) == entry["pools"]
    for clock, time in product(CLOCKS, TIMES):
        views, _ = observe(clock)
        test = entry["tests"][clock + "_" + time]
        full = set.union(*(join(r[time], views) for r in tables.values()))
        assert sorted(full) == test["all"]
        assert lower(full) == test["front"] == [v["bits"] for v in test["examples"]]
        for v in test["examples"]:
            witness(v, tables[frozenset(v["reserve"])][time], views)

    for clock in ("one", "erased", "two"):
        reference = entry["checks"][clock]
        assert len(reference["tests"]) == (4 if clock == "erased" else 16)
        best = []
        for buy, test in enumerate(reference["tests"]):
            views, charged = observe(clock, buy)
            assert buy == test["buy"] and charged == test["charged"]
            full = set.union(*(join(r["late"], views) for r in tables.values()))
            assert lower(full) == test["front"]
            target = sum(1 << i for i in range(0, len(views), 3))
            if target in full:
                best.append((charged.bit_count(), buy))
        n, buy = min(best)
        assert (reference["minimum"], reference["buy"]) == (n, buy)
        views, charged = observe(clock, buy)
        v = reference["example"]
        assert v["bits"] == target and charged == reference["charged"]
        witness(v, tables[frozenset(v["reserve"])]["late"], views)
        # A merged M/L pair cannot preserve M. Its M route would solve 3,2,0.
        history, _ = observe(clock)
        ambiguous = sum(
            1 << j
            for j, h in enumerate(history)
            if {i % 3 for i, s in enumerate(history) if s[:2] == h[:2]} == {1, 2}
        )
        assert charged == ambiguous and n == ambiguous.bit_count()
    print(
        entry["start"],
        len(tables),
        "pools, every withdrawal set and purchase checked",
        flush=True,
    )


def audit(F, data, archives, old, records):
    strict = {
        int(k): set(map(frozenset, seq)) for k, seq in archives["catalogues"].items()
    }
    pools = {
        frozenset(row["initial"]): reserve_sets(frozenset(row["initial"]), strict)
        for row in old["starts"]
        if row["fixed"]["support"] == 6
    }
    assert len(pools) == len(records) == 3
    for x in pools:
        assert not any(
            x < t < m < e for t, m, e in product(strict[3], strict[4], strict[5])
        )
    # Recompute the exact menu requirements on every resource subset under consideration.
    tests = {
        k: {
            R - frozenset(v)
            for x, res in pools.items()
            for R in res
            for v in combinations(R - x, 6 - k)
        }
        for k in [3, 4, 5]
    }
    for k, d in ((3, 3), (4, 2), (5, 0)):
        assert batch(F, data, list(tests[k]), d) == tests[k] & strict[k]
    permissive4 = batch(F, data, list(tests[4]), 3)
    permissive5 = batch(F, data, list(tests[5]), 1)
    assert permissive5 == tests[5] & set(map(frozenset, old["one_read"]))
    count = 0
    for entry in records:
        x = frozenset(entry["start"])
        tables = {
            p: possible(x, p, strict, permissive4, permissive5) for p in pools.pop(x)
        }
        inspect(entry, tables)
        count += int(footprint(entry, tables))
    assert not pools and count == 1


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    prior = json.loads((ROOT / "catalog42.json").read_bytes())
    old = json.loads((ROOT / "notice43.json").read_bytes())
    records = json.loads((ROOT / "window44.json").read_bytes())
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        tag = str(name)
        audit(F, data, prior[tag], old[tag], records[tag])
