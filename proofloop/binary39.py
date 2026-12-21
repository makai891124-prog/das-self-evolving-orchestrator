"""Post-test, exhaustively collapse binary-equivalent coordinate maps from the bounded mutation family."""

from .joint.blind import *


def analyze():
    records = read(ROOT / "offspring.json")
    moves = read(ROOT / "space.json")["moves"]
    parent = records["rounds"][0]["parent"]
    ids = {}
    tables = []
    labels = {}
    inputs = list(product((-1000, 1000), repeat=3))
    for src in sorted(records["results"]):
        fn = decode(src, "move")
        # Each coordinate in this mutation family uses only its own input components.
        assert not any(isinstance(n, ast.Name) and n.id == "t" for n in ast.walk(fn))
        shapes = {}
        for row in inputs:
            vals = []
            for start in range(-1000, 1001, 64):
                rv = list(range(start, min(1001, start + 64)))
                result = interpret(fn, *[[v] * len(rv) for v in row], rv, 0)
                assert len(result) == len(rv)
                vals.extend(int(r >= 0) for r in result)
            key = "".join("+" if v > 0 else "-" for v in row)
            shapes[key] = dict(
                positive=sum(vals),
                changes=[
                    i - 1000 for i in range(1, len(vals)) if vals[i] != vals[i - 1]
                ],
                first=vals[0],
            )
        sig = json.dumps(shapes, sort_keys=True)
        if sig not in ids:
            ids[sig] = len(tables)
            tables.append(shapes)
        labels[src] = ids[sig]
    locked = {}
    for i, s in enumerate(tables):
        for k, v in s.items():
            if v["positive"] in (0, 2001):
                locked.setdefault(k, []).append([i, v["first"]])
    both = [labels[x] for x in moves]
    blocked = {}
    for k in locked:
        # Count random scalars which flip this coordinate of the incumbent.
        counts = [abs(tables[i][k]["positive"] - 2001 * int(k[0] == "+")) for i in both]
        if not any(counts):
            blocked[k] = counts
    return dict(
        labels=labels,
        classes=tables,
        ancestor=labels[parent],
        deployed=both,
        blocked=blocked,
    )


if __name__ == "__main__":
    result = analyze()
    print(
        len(result["classes"]),
        result["blocked"],
        result["ancestor"],
        result["deployed"],
    )
    put(SRC / "binary39.json", result)
