"""Which bit, if any, can replace access to sealed history before menu four?"""

from .notice43 import (
    ROOT,
    normalized,
    bundles,
    setup40,
    charts,
    feasible41,
    mask,
    ids,
    atoms,
)
from functools import lru_cache
from itertools import product
import json

# Indices agree with window44. Each tuple is schedule, first message, receipt, second message.
TRIALS = tuple(
    (g, int((g == "E") ^ (flip == 3)), int(g == "E"), int((g == "M") ^ (flip == 4)))
    for flip in (0, 3, 4)
    for g in "EML"
)
TARGET = frozenset((2, 4, 5, 8))


def partition(group, rule):
    out = {}
    for j in group:
        out.setdefault(rule(j), []).append(j)
    return tuple(tuple(v) for v in out.values())


def view(t, c):
    def observe(j):
        g, a, b, r = TRIALS[j]
        return t[a], (c >> (2 * a + b)) & 1, r

    return partition(range(9), observe)


def combine(parts):
    # Only support sets minimal by inclusion can improve the final minimum.
    current = {0: ()}
    for group in parts:
        combos = {}
        for C, prior in current.items():
            for U, choice in group.items():
                combos.setdefault(C | U, prior + (choice,))
        current = {}
        for m in sorted(combos, key=lambda z: (z.bit_count(), z)):
            if not any(c & ~m == 0 for c in current):
                current[m] = combos[m]
    return current


def compact(record):
    if not record:
        return None
    support, details = record
    return dict(size=support.bit_count(), pool=ids(support), policy=list(details))


def research(start, levels, final, allowed):
    T, M, E = ([m for m in levels[k] if not start & ~m] for k in (3, 4, 5))
    L = [m for m in final if not start & ~m]
    # L occurs under both first messages. Its fourth list must extend the third.
    choices = sorted(t for t in T if any(not t & ~m for m in M))
    # A group consisting only of M must protect M3. Thus m must sit inside a zero-read end.
    loose = sorted(
        {e ^ bit for e in E for bit in atoms(e & ~start) if allowed(e ^ bit)}
    )

    @lru_cache(None)
    def menus(t, group, goal):
        out = {}
        schedules = sorted({TRIALS[j][0] for j in group})
        if schedules == ["M"]:
            assert 4 in group and 4 in goal
        for m in loose if schedules == ["M"] else M:
            if t & ~m:
                continue
            ends = []
            for g in schedules:
                protect = any(j in goal and TRIALS[j][0] == g for j in group)
                options = L if g == "L" else E
                ends.append(
                    [v for v in options if (m & ~v).bit_count() <= int(not protect)]
                )
            for seq in product(*ends):
                U = m
                for e in seq:
                    U |= e
                if U not in out:
                    out[U] = dict(
                        cases=list(group),
                        third=ids(t),
                        fourth=ids(m),
                        final={g: ids(e) for g, e in zip(schedules, seq)},
                    )
        return out

    def common(goal, code):
        best = None
        for route in product(choices, repeat=2):
            parts = [menus(route[TRIALS[g[0]][1]], g, goal) for g in view(route, code)]
            if not all(parts):
                continue
            for support, witness in combine(parts).items():
                if best is None or support.bit_count() < best[0].bit_count():
                    best = support, witness
        return compact(best)

    late = sorted(
        {
            t
            for t in choices
            if any(not t & ~m and any(not m & ~e for e in L) for m in M)
        }
    )
    assert len(late) == 1
    route = (late[0], late[0])
    # Compute a reserve witness for complete history before investigating all encoders.
    groups = partition(range(9), lambda j: TRIALS[j][1:])
    base = combine([menus(late[0], g, TARGET) for g in groups])
    U = min(base, key=lambda u: (u.bit_count(), u))
    assert U.bit_count() == 6

    @lru_cache(None)
    def tree(group, fieldset, pool, early):
        # Prefetching must finish before the second message. Using that message
        # at the actuator is still free after the archive access window closes.
        rows = partition(group, lambda j: TRIALS[j][-1])
        ready = [
            next(
                (v for s, v in menus(late[0], g, TARGET).items() if not s & ~pool), None
            )
            for g in rows
        ]
        if all(v is not None for v in ready):
            return 0, (dict(cases=list(group), current=ready) if early else ready[0])
        best = None
        for name in fieldset:
            labels = partition(
                group, lambda j: tuple(TRIALS[j][1 if f == "a" else 2] for f in name)
            )
            if len(labels) == 1:
                continue
            children = [tree(g, fieldset, pool, early) for g in labels]
            if any(c is None for c in children):
                continue
            n = len(group) + sum(c[0] for c in children)
            if best is None or n < best[0]:
                best = n, dict(
                    cases=list(group), read=name, then=[c[1] for c in children]
                )
        return best

    def best(code, fields, pool, early=False):
        groups = (
            partition(
                range(9), lambda j: (code >> (2 * TRIALS[j][1] + TRIALS[j][2])) & 1
            )
            if early
            else view(route, code)
        )
        answers = [tree(group, fields, pool, early) for group in groups]
        if any(v is None for v in answers):
            return None
        return dict(cost=sum(x[0] for x in answers), steps=[x[1] for x in answers])

    results = []
    for code in range(16):
        info = {}
        for service, fields in [("separate", ("a", "b")), ("joint", ("ab",))]:
            actual = best(code, fields, U)
            relaxed = best(code, fields, -1)
            assert actual["cost"] == relaxed["cost"]
            info[service] = actual
            first = best(code, fields, U, True)
            assert first["cost"] == best(code, fields, -1, True)["cost"]
            info[service + "_prefetch"] = first
        results.append(dict(code=code, **info))
    partial = []
    for bits in range(8):
        keep = frozenset([4] + [j for i, j in enumerate((2, 5, 8)) if bits >> i & 1])
        partial.append(
            dict(
                protect=sorted(keep),
                only_action=common(keep, 0),
                first=common(keep, 12),
                receipt=common(keep, 10),
            )
        )
    print(
        ids(start),
        "thirds",
        list(map(ids, choices)),
        "free",
        [r["code"] for r in results if r["separate"]["cost"] == 0],
        "receipt",
        [p["receipt"]["size"] if p["receipt"] else None for p in partial],
        flush=True,
    )
    return dict(
        start=ids(start),
        thirds=list(map(ids, choices)),
        forced=ids(late[0]),
        pool=ids(U),
        readout=results,
        partial=partial,
    )


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    old = json.loads((ROOT / "catalog42.json").read_bytes())
    prior = json.loads((ROOT / "notice43.json").read_bytes())
    receipt = {}
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        panels = charts(F, data)

        @lru_cache(None)
        def allowed(c):
            return all(feasible41(r, c, 3) for r in panels.values())

        lev = {
            int(k): list(map(mask, v)) for k, v in old[str(name)]["catalogues"].items()
        }
        active = prior[str(name)]
        final = list(map(mask, active["one_read"]))
        receipt[str(name)] = [
            research(mask(row["initial"]), lev, final, allowed)
            for row in active["starts"]
            if row["fixed"]["support"] == 6
        ]
    path = ROOT / "memory45.json"
    if path.exists():
        assert receipt == json.loads(path.read_bytes())
    else:
        path.write_text(json.dumps(receipt, indent=1) + "\n", encoding="utf8")
