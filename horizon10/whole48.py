"""Bounded direct search of the full prescribed-border OA(100,5,10,2)."""

from itertools import combinations, product
import json
import z3
from time import monotonic

BORDER = ("0123456789", "0214367895", "0341275968")
PAIRS = tuple(combinations(range(5), 2))


def projections(row):
    return tuple((i, j, row[i], row[j]) for i, j in PAIRS)


def search(milliseconds):
    start = monotonic()
    fixed = [(0, c, c, c, c) for c in range(10)] + [
        (r, 0, *(int(x[r]) for x in BORDER)) for r in range(1, 10)
    ]
    taken = {k for p in fixed for k in projections(p)}
    assert len(taken) == 190
    keys = {
        (i, j, x, y): []
        for i, j in PAIRS
        for x, y in product(range(10), repeat=2)
        if (i, j, x, y) not in taken
    }
    variables = {}
    for r, c in product(range(1, 10), repeat=2):
        for a, b, d in product(range(10), repeat=3):
            row = (r, c, a, b, d)
            sig = projections(row)
            if taken.isdisjoint(sig):
                bit = variables[row] = z3.Bool("x" + "".join(map(str, row)))
                for k in sig:
                    keys[k].append((bit, 1))
    solver = z3.SolverFor("QF_FD")
    solver.set(timeout=milliseconds)
    for options in keys.values():
        assert options
        solver.add(z3.PbEq(options, 1))
    result = solver.check()
    out = dict(
        version=z3.get_version_string(),
        ms=milliseconds,
        variables=len(variables),
        fixed=len(fixed),
        uncovered=len(keys),
        min_degree=min(map(len, keys.values())),
        max_degree=max(map(len, keys.values())),
        status=str(result),
        elapsed=round(monotonic() - start, 3),
    )
    if result == z3.sat:
        witness = sorted(
            fixed
            + [row for row, v in variables.items() if z3.is_true(solver.model()[v])]
        )
        assert (
            len(witness) == 100
            and len({k for p in witness for k in projections(p)}) == 1000
        )
        out["squares"] = ["".join(str(p[i]) for p in witness) for i in (2, 3, 4)]
    elif result == z3.unknown:
        out["reason"] = solver.reason_unknown()
    return out


if __name__ == "__main__":
    print(json.dumps(search(30000), indent=2))
