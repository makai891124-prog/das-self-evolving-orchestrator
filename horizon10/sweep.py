"""Finite upper bound after both initially fixed coordinates are released."""

from .trade import *
from incidence.corners import relative
from combinatorics.transversal import analyze


def images(a, b):
    for i, j in [(0, 0)] + list(combinations(ID, 2)):
        p = list(ID)
        p[i], p[j] = p[j], p[i]
        for transposed in (0, 1):
            yield tuple(
                normalize(
                    tuple(
                        z[10 * p[x] + y] if not transposed else z[10 * x + p[y]]
                        for x in ID
                        for y in ID
                    )
                )
                for z in (a, b)
            )


def sweep(source):
    a, b, c = seed(source)
    pools = list(map(bundles, (a, b, c)))
    original = set(images(a, b))
    reference = search(a, b, 9)
    if dict(reference["defects"]) != {9: 1}:
        raise ValueError("positive control")
    profile = Counter()
    screened = Counter()
    exact = []
    total = 0
    for k, (X, Y) in enumerate(combinations(pools, 2)):
        for i, x in enumerate(X):
            for j, y in enumerate(Y):
                total += 1
                h = 100 - pairs(x, y)
                screened[h] += 1
                if h > 8:
                    continue
                masks = [m for _, m in near(x, y, ALL, 0, 0, 0)]
                m = max(map(len, packing(masks)))
                profile[str((h, m))] += 1
                if h + 10 - m > 8:
                    continue
                if (x, y) in original:
                    continue
                r = search(x, y, 8 - h)
                exact.append(dict(pool=k, pair=[i, j], defect=h, capacity=m, **r))
                if r["defects"]:
                    raise ArithmeticError("new score")
        print(k, total, len(exact), flush=True)
    ns = set((x, y) for x in pools[0] for y in pools[1] if (x, y) in original)
    if ns != original:
        raise ValueError("equivalent copies missing")
    return dict(
        seed=PIN,
        reference=reference,
        dimensions=list(map(len, pools)),
        total=total,
        deficit=screened,
        profile=profile,
        copies=len(original),
        freed=exact,
    )


if __name__ == "__main__":
    r = sweep(Path(sys.argv[1]))
    print(r["total"], r["copies"], len(r["freed"]), r["freed"][:1])
    put(HERE / "bound.json", r)
