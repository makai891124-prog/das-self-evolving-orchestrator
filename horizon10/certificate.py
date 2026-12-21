"""A second obstruction via counting cheap symbol classes, independent of completion DFS."""

from .trade import *
from combinatorics.transversal import analyze, transversals
from functools import lru_cache
from incidence.lines import lines
from collections import defaultdict


def shortfall(x, y):
    # Recompute minimum non-perfect cost on each residual, ignoring disjointness
    # for positive-cost lines. Traverse columns in the reverse of row recursion.
    def cheap(free, limit):
        def walk(col, used, u, v, cost):
            if col < 0:
                return int(cost > 0)
            count = 0
            for r in ID:
                if used >> r & 1:
                    continue
                t = 10 * r + col
                if not (free >> t & 1):
                    continue
                n = 1 << x[t]
                m = 1 << y[t]
                delta = bool(u & n) + bool(v & m)
                if cost + delta <= limit:
                    count += walk(col - 1, used | (1 << r), u | n, v | m, cost + delta)
            return count

        return walk(9, 0, 0, 0, 0)

    common = sorted(set(transversals(x)) & set(transversals(y)))
    hist = Counter()
    deficit = 100 - pairs(x, y)
    budget = 8 - deficit
    for k in range(10 - budget, min(10, len(common)) + 1):
        for subset in combinations(common, k):
            if any(a & b for a, b in combinations(subset, 2)):
                continue
            left = 10 - k
            if not left:
                raise ArithmeticError("complete")
            cap = budget // left
            # If t classes cost at most cap and the rest cost at least cap+1,
            # then total >= (cap+1)*left-cap*t.
            need = ((cap + 1) * left - budget + cap - 1) // cap
            n = cheap(ALL ^ sum(subset), cap)
            if n >= need:
                raise ArithmeticError("simple counting obstruction failed")
            hist[(k, cap, need, n)] += 1
    return [[*z, hist[z]] for z in sorted(hist)]


def audit(src):
    a, b, c = seed(src)
    info, mates = analyze(a)
    if b not in mates or c not in mates:
        raise ValueError("control")
    record = scan([a] + mates, [set(range(1, len(mates) + 1))] + [{0} for _ in mates])
    hist = Counter()
    cap = Counter()
    for w in mates:
        ll = list(lines(a, w))
        m = max(map(len, packing(ll)))
        if m >= 3 and w != b:
            raise ValueError("different capable pair")
        hist[len(ll)] += 1
        cap[m] += 1
    r = read_bound()
    extras = []
    options = bundles(a)
    for v in r["freed"]:
        if v["pool"] != 0 or v["pair"][1] != 0:
            raise ValueError("case drift")
        extras.append(shortfall(options[v["pair"][0]], b))
    profile = Counter(pairs(x, y) for x, y in combinations(mates, 2))
    # No partner data is redistributed. Retain only counts and indices.
    return dict(
        lines=info["lines"],
        mates=len(mates),
        common=hist,
        capacity=cap,
        overlays=profile,
        borders=record["count"],
        compatible=[w["quality"] for w in record["wedges"]],
        control=shortfall(a, b),
        other=extras,
    )


def read_bound():
    return json.loads((HERE / "bound.json").read_bytes())


if __name__ == "__main__":
    r = audit(Path(sys.argv[1]))
    print(
        r["mates"],
        r["capacity"],
        r["borders"],
        r["compatible"],
        r["control"],
        r["other"][:1],
    )
    put(HERE / "counts.json", r)
