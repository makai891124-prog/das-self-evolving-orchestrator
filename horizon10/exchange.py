"""Ask which catalog sizes can replace honest questions under one late outage."""

from .outage import *
import z3


def charts(F, data):
    # Bit positions represent terminal identifiers. Each question partitions the same 18 worlds.
    table = {}
    for i, (one, two, goal, q, levels) in data.items():
        n = len(goal)
        full = (1 << n) - 1
        old = sum(1 << t for t in one)
        hits = [0] * n
        for t in two:
            bit = 1 << t
            for j, v in enumerate(F[t]):
                if v >= goal[j]:
                    hits[j] |= bit
        questions = set()
        for t in q:
            for c in set(F[t]):
                x = sum((y <= c) << j for j, y in enumerate(F[t]))
                if x != full:
                    questions.add(min(x, x ^ full))
        table[i] = (full, old, hits, sorted(questions))
    return table


def allowed(S, chart):
    m, old, hits, q = chart
    v = -1
    for bit in atoms(S):
        v &= hits[bit.bit_length() - 1]
    return v


def feasible41(chart, chosen, d):
    allw, old, hits, q = chart

    @lru_cache(None)
    def ok(S, h):
        a = allowed(S, chart)
        if a & old or (a & chosen).bit_count() >= 2:
            return True
        if not h:
            return False
        for x in q:
            u = S & x
            if u and u != S and ok(u, h - 1) and ok(S ^ u, h - 1):
                return True
        return False

    return ok(allw, d)


def find41(F, data, panels, d, limit):
    # Exact lazy construction. Failure for an unconstrained start induces its entire monotone constraint.
    solver = z3.Solver()
    solver.set(random_seed=1)
    selectors = [z3.Bool("slot" + str(t)) for t in range(len(F))]
    solver.add(z3.AtMost(*selectors, limit))
    added = []
    leaves = {}

    def formula(i):
        chart = panels[i]
        full, old, hits, qs = chart

        @lru_cache(None)
        def ok(S, h):
            a = allowed(S, chart)
            if a & old:
                return True
            clauses = []
            if h:
                seen = set()
                for x in qs:
                    u = S & x
                    if not u or u == S or u in seen:
                        continue
                    seen.update((u, S ^ u))
                    left = ok(u, h - 1)
                    if left is False:
                        continue
                    right = ok(S ^ u, h - 1)
                    if right is False:
                        continue
                    if left is True and right is True:
                        return True
                    clauses.append(
                        left
                        if right is True
                        else right if left is True else z3.And(left, right)
                    )
            if a.bit_count() >= 2:
                if a not in leaves:
                    leaves[a] = z3.AtLeast(
                        *[selectors[t.bit_length() - 1] for t in atoms(a)], 2
                    )
                clauses.append(leaves[a])
            if not clauses:
                return False
            return clauses[0] if len(clauses) == 1 else z3.Or(clauses)

        return ok(full, d)

    priority = sorted(data, key=lambda i: data[i][-1][d].bit_count())
    while True:
        status = solver.check()
        if status == z3.unsat:
            return dict(unsat=added)
        assert status == z3.sat
        model = solver.model()
        slots = sorted(
            int(v.name()[4:])
            for v in model.decls()
            if v.name().startswith("slot") and z3.is_true(model[v])
        )
        assert len(slots) <= limit
        chosen = sum(1 << t for t in slots)
        failed = next(
            (i for i in priority if not feasible41(panels[i], chosen, d)), None
        )
        if failed is None:
            return dict(slots=slots)
        assert failed not in added
        added.append(failed)
        solver.add(formula(failed))


def solve_panel(name, Z, b):
    F, data, _ = setup40(name, Z, b)
    panels = charts(F, data)
    out = []
    for slots in [3, 4]:
        for d in (1, 2, 3):
            v = find41(F, data, panels, d, slots)
            print(name, slots, d, v, flush=True)
            out.append(dict(slots_limit=slots, d=d, **v))
            if "slots" in v:
                break
    return out


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for i in (334, 336, 341):
        put(ROOT / f"exchange{i}.json", solve_panel(i, Z, b))
