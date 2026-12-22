"""Independent four-place infeasibility check on the raw zero-query cover constraints."""

from .outage import *
import z3


def verify_size(name, Z, b):
    F, data, _ = setup40(name, Z, b)
    res = json.loads((ROOT / "insurance40.json").read_bytes())[str(name)]
    slots = res["example"]
    assert len(slots) == len(set(slots)) == 5
    rows = []
    for i, (one, two, goal, q, levels) in data.items():
        capable = {t for t in two if all(x >= g for x, g in zip(F[t], goal))}
        assert not capable.intersection(one)
        assert sum(1 << t for t in capable) == levels[0]
        for lost in slots:
            assert any(t != lost and t in capable for t in slots)
        rows.append(capable)
    ids = sorted(set.union(*rows))
    opt = {t: z3.Bool(f"T{t}") for t in ids}
    solver = z3.Solver()
    solver.add(z3.AtMost(*opt.values(), 4))
    for row in rows:
        solver.add(z3.AtLeast(*[opt[t] for t in sorted(row)], 2))
    assert solver.check() == z3.unsat
    print(name, len(ids), len(rows), "four excluded, five verified", flush=True)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for name in (334, 336, 341):
        verify_size(name, Z, b)
