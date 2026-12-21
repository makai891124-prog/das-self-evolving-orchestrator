"""Generate tests from local proposals. Only paid observations enter these routines."""

import ast
from math import isqrt
from ..summit.program import parse, run


def distance(a, b):
    return isqrt(sum((u - v) * (u - v) for u, v in zip(a, b)) // len(a))


def scale(y):
    m = min(y)
    width = max(1e-12, max(y) - m)
    return [round(100 * (v - m) / width) for v in y]


def compile_signals(sources):
    return {k: parse(v, k) for k, v in sources.items()}


def observe(f, x, values):
    if len(x) != 12 or len(values) != 12:
        raise ValueError("requires twelve paid samples")
    y = scale(values)
    # Leave each point out of its own spatial prediction. Integer distance only.
    order = [
        sorted((distance(v, w), j) for j, w in enumerate(x) if i != j)
        for i, v in enumerate(x)
    ]
    nearest = [v[0][0] for v in order]
    perm = run(f["null"], y)
    if sorted(perm) != sorted(y):
        raise ValueError("invalid control")

    def error(v, n):
        predicted = [sum(v[j] for _, j in row[:n]) // n for row in order]
        return run(f["check"], v, predicted)

    stats = {}
    for n in [1, 3]:
        a = error(y, n)
        b = error(perm, n)
        stats["loss" + str(n)] = a
        stats["advantage" + str(n)] = b - a
    for name in ["cue", "policy"]:

        def probe(v):
            return run(f[name], v, *([nearest] if name == "policy" else []))

        stats[name] = probe(y)
        stats[name + "_contrast"] = probe(y) - probe(perm)
    stats.update(
        average=sum(y),
        ties=y.count(min(y)),
        spread=len(set(y)),
        proximity=sum(nearest),
        isolation=nearest[y.index(min(y))],
        recent_min=min(y[6:]) - min(y[:6]),
        position=y.index(min(y)),
    )
    return stats


def field(x, values, candidates, f):
    weights = run(f["mass"], scale(values))
    if len(weights) != len(values) or min(weights) < 0 or max(weights) <= 0:
        raise ValueError("invalid mass")
    nearest = []
    attraction = []
    for q in candidates:
        ds = [distance(row, q) for row in x]
        affinity = [100000000 // (7500 + d * d) for d in ds]
        attraction.append(
            1000
            * sum(a * w for a, w in zip(affinity, weights))
            // (sum(affinity) * max(weights))
        )
        nearest.append(min(ds))
    return attraction, nearest


def field_choice(components, power):
    a, n = components
    return max(range(len(n)), key=lambda i: 10 * a[i] + power * n[i])


def apply(tree, z):
    while isinstance(tree, list):
        k, t, left, right = tree
        tree = left if z[k] <= t else right
    return tree


def route(stage, z, available):
    return apply(stage["on" if available else "off"]["tree"], z)


def allocate(stage, left, right):
    a, b = [apply(stage["budget"]["tree"], z) for z in [left, right]]
    if a == b:
        return [15, 15]
    return [18, 12] if a > b else [12, 18]
