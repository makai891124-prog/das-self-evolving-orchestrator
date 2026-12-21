"""A finite mate graph, plus an independent pointwise relation search."""

from itertools import product, combinations
from collections import Counter
from pathlib import Path
from .forest import expand, validate
from .symbol_cover import check
import json, sys

HERE = Path(__file__).resolve().parent


def pairs(a, b):
    return len(set(zip(a, b, strict=True)))


def terms(a, b, c, d):
    return [(a, b), (c, b), (a, d), (c, d)]


def mine():
    # Search small integral linear identities on all local equality types.
    # The queried corner has unit coefficient. Equal histograms must cancel.
    hypotheses = []
    for t in product((-1, 0, 1), repeat=3):
        v = t + (1,)
        if sum(v):
            continue
        successes = []
        for x, y in product((0, 1), repeat=2):
            residual = Counter()
            for coef, k in zip(v, terms(0, 0, x, y)):
                residual[k] += coef
            if not any(residual.values()):
                successes.append((x, y))
        hypotheses.append((len(successes), v, successes))
    return sorted(hypotheses, reverse=True)


def relation(a, b, c, d, law):
    n = check([a, b, c])
    if check([a, b, d]) != n or min(pairs(a, b), pairs(c, b), pairs(a, d)) != n * n:
        raise ValueError("open premises")
    counts = Counter()
    active = []
    for i, z in enumerate(zip(a, b, c, d, strict=True)):
        if (int(z[0] != z[2]), int(z[1] != z[3])) in law[2]:
            continue
        active.append(i)
        for coef, k in zip(law[1], terms(*z)):
            counts[k] += coef
    mass = sum(max(0, -y) for y in counts.values())
    score = pairs(c, d)
    if mass != n * n - score:
        raise ArithmeticError("a count in the fourth corner was mispredicted")
    return dict(
        active=active,
        missing=mass,
        shape=[sum(u != v for u, v in zip(l, r)) for l, r in [(a, c), (b, d)]],
        score=score,
        change=(
            [[i, j, s] for (i, j), s in sorted(counts.items()) if s]
            if mass <= 2
            else []
        ),
    )


def paths(nb):
    for i, b in enumerate(nb):
        for j in sorted(b):
            if j <= i:
                continue
            for w in sorted(b - {j}):
                for z in sorted(nb[j] - {i, w}):
                    yield i, j, z, w


def report(g):
    sq = list(map(tuple, g["squares"]))
    rows = g["profile"]
    stats = validate(dict(squares=sq, profile=rows), 19)
    nb = [set() for _ in sq]
    for i, r in enumerate(rows):
        for j in r["adjacent"]:
            nb[i].add(j)
            nb[j].add(i)
            if pairs(sq[i], sq[j]) != 100:
                raise ValueError("edge")
    frontier = list(range(len(rows), len(sq)))
    hidden = [
        (i, j) for i, j in combinations(frontier, 2) if pairs(sq[i], sq[j]) == 100
    ]
    law = mine()[0]
    hist = Counter()
    cycles = set()
    best = {}
    for path in paths(nb):
        a, b, c, d = path
        r = relation(*(sq[u] for u in path), law)
        m = r["missing"]
        hist[m] += 1
        if not m:
            cycles.add(tuple(sorted(path)))
            if d not in nb[c]:
                raise ValueError("edge missing")
        if m <= 2:
            best.setdefault(m, dict(path=path, **r))
    witnesses = {
        m: dict(**v, digits=["".join(map(str, sq[u])) for u in v["path"]])
        for m, v in best.items()
    }
    return dict(
        stats=stats,
        law=mine(),
        extra=hidden,
        missing=hist,
        cycles=sorted(cycles),
        witnesses=witnesses,
        oldFrontier=Counter(z["resolutions"] for z in rows[509:657]),
        oldNew=len({j for z in rows[509:657] for j in z["adjacent"] if j >= 657}),
        oldDirect=sum(
            pairs(sq[i], sq[j]) == 100 for i, j in combinations(range(509, 657), 2)
        ),
    )


def compute(target):
    root = json.loads((HERE / "fibres.json").read_bytes())
    sq, rows = expand([tuple(map(int, q)) for q in root["seeds"]], 19)
    g = dict(squares=sq, profile=rows)
    target.write_text(json.dumps(g))
    return g


if __name__ == "__main__":
    p = Path(sys.argv[1])
    g = json.loads(p.read_bytes()) if p.exists() else compute(p)
    data = report(g)
    print(data["stats"], data["cycles"], data["extra"])
    from proofloop.observe.journal import put

    put(HERE / "rectangles.json", data)
