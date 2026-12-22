"""Contingent cancellation under ambiguous and audited grant announcements."""

from .notice43 import (
    ROOT,
    charts,
    setup40,
    bundles,
    normalized,
    feasible41,
    ids,
    mask,
    atoms,
)
from functools import lru_cache
from itertools import product, combinations
import json

TIMES = {"early": (4,), "late": (5,), "flex": (4, 5)}
CLOCKS = [
    "blind",
    "receipts",
    "first",
    "second",
    "timely",
    "advance",
    "one",
    "erased",
    "two",
]


def contexts(clock, buy=0):
    # Bit zero flips the first announcement, bit one the second.
    corruptions = range(4 if clock == "two" else 3 if clock in ("one", "erased") else 1)
    rows = []
    for fault in corruptions:
        for i in range(3):
            E, M = i == 0, i == 1
            if clock in ("one", "two", "erased"):
                j = False if clock == "erased" else E ^ bool(fault & 1)
                r = M ^ bool(fault & 2)
                verify = not E and bool(buy & (1 << (int(j) * 2 + int(r))))
                obs = (j, (E, r, M if verify else None), i)
            else:
                verify = False
                obs = dict(
                    blind=(0, 0, 0),
                    receipts=(0, E, i),
                    first=(E, E, i),
                    second=(0, i, i),
                    timely=(E, i, i),
                    advance=(i, i, i),
                )[clock]
            rows.append((i, obs, verify))
    return rows


def resources(x, levels):
    # Universally feasible pools contain some strict lists of all three sizes.
    tier = [[m for m in levels[k] if not x & ~m] for k in (3, 4, 5)]
    return sorted(
        {t | m | e for t, m, e in product(*tier) if (t | m | e).bit_count() == 6}
    )


def choices(x, reserve, levels, one, allows):
    menus = []
    for count in (1, 2, 3):
        possible = [
            x | sum(items) for items in combinations(atoms(reserve & ~x), count)
        ]

        def ok(C, i):
            if count == 1:
                return i == 0 or C in levels[3]
            if count == 2:
                return C in levels[4] or i == 1 and allows(C)
            return C in levels[5] or i == 2 and C in one

        menus.append({C: tuple(ok(C, i) for i in range(3)) for C in possible})
    return menus


def policy(menus, signals, times):
    # At each deployment, split the remaining possibilities by the new message.
    # An integer mask records precisely which labelled trials used a cancellation.
    def visit(worlds, s, old, free):
        if s == 3:
            return {0: ()}
        groups = {}
        for i in worlds:
            groups.setdefault(signals[i][1][s], []).append(i)
        outcomes = {0: ()}
        for subset in groups.values():
            options = {}
            for act, eligible in menus[s].items():
                if not all(eligible[signals[j][0]] for j in subset):
                    continue
                removed = (old & ~act).bit_count()
                if removed and (removed > 1 or not free or s + 3 not in times):
                    continue
                event = sum(1 << j for j in subset) if removed else 0
                for bits, desc in visit(
                    subset, s + 1, act, free and not removed
                ).items():
                    options.setdefault(bits | event, ((s, tuple(subset), act),) + desc)
            if not options:
                return {}
            joint = {}
            for a, b in product(outcomes, options):
                joint.setdefault(a | b, outcomes[a] + options[b])
            outcomes = joint
        return outcomes

    return visit(range(len(signals)), 0, 0, True)


def outcomes(tables, signals, times):
    found = {}
    for reserve, menus in tables:
        for bits, trace in policy(menus, signals, times).items():
            found.setdefault(bits, (reserve, trace))
    return found


def minimal(found):
    return sorted(m for m in found if all(y & m != y for y in found if y != m))


def example(bits, choice, signals):
    reserve, trace = choice
    grid = [[None] * 3 for _ in signals]
    for s, group, C in trace:
        for i in group:
            grid[i][s] = ids(C)
    return dict(bits=bits, reserve=ids(reserve), paths=grid)


def payments(tables, clock):
    # Verification is bought before selecting the four-slot menu.
    # The public table charges every matching history. E is already known by then.
    offers = {}
    for buy in range(4 if clock == "erased" else 16):
        signals = contexts(clock, buy)
        paid = sum(1 << i for i, (_, _, price) in enumerate(signals) if price)
        by = outcomes(tables, signals, TIMES["late"])
        offers[buy] = (paid, by, signals)
    target = sum(1 << j for j, (i, _, _) in enumerate(signals) if i == 0)
    pays = [(p.bit_count(), buy) for buy, (p, by, _) in offers.items() if target in by]
    n, buy = min(pays)
    paid, by, signals = offers[buy]
    return dict(
        minimum=n,
        buy=buy,
        charged=paid,
        example=example(target, by[target], signals),
        tests=[
            dict(buy=q, charged=p, front=minimal(f)) for q, (p, f, _) in offers.items()
        ],
    )


def panel(F, data, prior, notice):
    levels = {int(k): {mask(t) for t in v} for k, v in prior["catalogues"].items()}
    one = {mask(v) for v in notice["one_read"]}
    panels = charts(F, data)

    @lru_cache(None)
    def allows(C):
        return all(feasible41(chart, C, 3) for chart in panels.values())

    report = []
    for row in notice["starts"]:
        if row["fixed"]["support"] != 6:
            continue
        x = mask(row["initial"])
        tables = [(p, choices(x, p, levels, one, allows)) for p in resources(x, levels)]
        tests = {}
        for clock, times in product(CLOCKS, TIMES):
            signals = contexts(clock)
            by = outcomes(tables, signals, TIMES[times])
            tests[clock + "_" + times] = dict(
                all=sorted(by),
                front=minimal(by),
                examples=[example(m, by[m], signals) for m in minimal(by)],
            )
        checks = {clock: payments(tables, clock) for clock in ("one", "erased", "two")}
        print(
            ids(x),
            "pools",
            len(tables),
            "checks",
            [v["minimum"] for v in checks.values()],
            flush=True,
        )
        report.append(dict(start=ids(x), pools=len(tables), tests=tests, checks=checks))
    return report


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    a42 = json.loads((ROOT / "catalog42.json").read_bytes())
    a43 = json.loads((ROOT / "notice43.json").read_bytes())
    receipt = {}
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        receipt[str(name)] = panel(F, data, a42[str(name)], a43[str(name)])
    path = ROOT / "window44.json"
    if path.exists():
        assert receipt == json.loads(path.read_bytes())
    else:
        path.write_text(json.dumps(receipt, indent=1) + "\n", encoding="utf8")
