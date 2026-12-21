"""Repair a failed comparator using counterexamples and finite expression search."""

from itertools import combinations, product
from ..summit.program import parse, run
from .journal import HERE, put, read
from .fit import program


def probes():
    return [
        ([2], [2], [3], [3], False),
        ([1], [2], [3], [3], True),
        ([2], [2], [2], [3], True),
        ([1, 7], [3, 3], [9, 9], [9, 9], False),
        ([1, 3], [2, 3], [9, 9], [9, 9], True),
        ([2, 3], [2, 3], [8, 9], [9, 9], True),
        ([2, 3], [2, 3], [9, 8], [8, 9], False),
        ([3], [1], [9], [7], False),
        ([1], [2], [4], [7], True),
        ([1], [2], [8], [7], False),
        ([2], [1], [7], [8], False),
        ([1, 1], [2, 1], [6, 12], [9, 9], False),
        ([1, 2], [2, 2], [9, 8], [9, 9], True),
        ([1, 2], [2, 1], [5, 5], [8, 8], False),
        ([2, 2], [2, 2], [2, 7], [2, 9], True),
        ([1, 2], [1, 2], [2, 7], [2, 9], True),
    ]


def synthesize():
    # Induce the shortest conjunction of Boolean clauses consistent with the examples.
    trained = read(HERE / "trained.json")
    old = parse(program(trained["selected"]["judge"]), "judge")
    atoms = [
        f"{fold}({a}[i]{op}{b}[i] for i in range(len(a)))"
        for a, b in [("a", "b"), ("c", "d")]
        for fold in ["all", "any"]
        for op in ["<=", "<", "==", ">=", ">"]
    ]

    def make(s):
        return "def judge(a,b,c,d):\n    return " + s

    rows = probes()
    mask = sum(1 << i for i, (*_, ok) in enumerate(rows) if ok)

    def signature(fn):
        return sum(1 << i for i, (*x, _) in enumerate(rows) if run(fn, *x))

    original = signature(old)
    if original == mask:
        return dict(text=program(trained["selected"]["judge"]), errors=[])
    errors = [i for i in range(len(rows)) if ((original ^ mask) >> i) & 1]
    codes = {s: signature(parse(make(s), "judge")) for s in atoms}
    options = {}
    for a, b in product(atoms, repeat=2):
        z = codes[a] | codes[b]
        if (z & mask) == mask:
            expr = a if a == b else "(" + a + " or " + b + ")"
            if z not in options or len(expr) < len(options[z]):
                options[z] = expr
    for count in range(1, 5):
        for keys in sorted(
            combinations(options, count),
            key=lambda ks: sum(len(options[k]) for k in ks),
        ):
            matched = (1 << len(rows)) - 1
            for key in keys:
                matched &= key
            if matched == mask:
                text = make(" and ".join(options[v] for v in keys))
                f = parse(text, "judge")
                if signature(f) != mask:
                    raise ValueError("compiler mismatch")
                return dict(
                    text=text, errors=errors, search=len(options), clauses=count
                )
    raise ValueError("no consistent gate")


def guard(f, a, b, c, d):
    if not (a and len(a) == len(b) == len(c) == len(d)):
        raise ValueError("unpaired")
    return run(f, a, b, c, d)


if __name__ == "__main__":
    doc = synthesize()
    put(HERE / "gate.json", doc)
    print(doc)
