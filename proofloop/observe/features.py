"""Typed lifting and symbolic feature search on the paid side of the pipe."""

import ast
from ..summit.program import parse, run


def ports(x, y, q):
    # Only expose objects that already crossed the payment boundary.
    return dict(x=x, y=y, q=q)


def lift(source, raw):
    """Find a minimal suffix shape for each actually read argument."""
    from itertools import product

    f = parse(source, "sense")
    names = [p.arg for p in f.args.args]
    used = {
        n.id
        for n in ast.walk(f)
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
    }

    def levels(v):
        yield v
        while isinstance(v, list) and v:
            v = v[0]
            yield v

    variants = [list(levels(raw[k])) if k in used else [None] for k in names]
    for idx in sorted(product(*(range(len(v)) for v in variants)), key=sum):
        try:
            if type(run(f, *(v[j] for v, j in zip(variants, idx)))) == int:
                return {k: d for k, d in zip(names, idx) if k in used}
        except (ValueError, TypeError, IndexError, KeyError, ZeroDivisionError):
            pass
    raise ValueError("no integer shape")


def row_cost(x, q):
    return sum(abs(q[i] - x[i]) for i in range(len(q)))


def certify(source, sample):
    import inspect

    f = parse(source, "sense")
    shape = lift(source, sample)
    if shape != {"x": 1, "q": 0} or ast.dump(f.body[0]) != ast.dump(
        ast.parse(inspect.getsource(row_cost)).body[0].body[0]
    ):
        raise ValueError("unreviewed lifted function")
    return shape


def avg(z):
    return sum(z) // len(z)


def center(z):
    m = avg(z)
    return [t - m for t in z]


def bank(x, y, q):
    # Inputs have no identifiers. Construct typed reductions from scalar,
    # history, feature and history-by-feature arrays. Nothing here reads labels at q.
    res = {}

    def reduce(name, v):
        res[name + "/min"] = min(v)
        res[name + "/max"] = max(v)
        res[name + "/mean"] = avg(v)

    d = len(q)
    h = {}
    f = {}
    h["lift"] = [row_cost(r, q) // d for r in x]
    h["y"] = y
    for op, fn in [("abs", abs), ("square", lambda t: t * t), ("signed", lambda t: t)]:
        m = [[fn(a - b) for a, b in zip(q, r)] for r in x]
        h[op] = [avg(r) for r in m]
        f[op] = [avg(c) for c in zip(*m)]
    for k, v in h.items():
        if k == "abs":
            continue
        reduce(k, v)
        if k == "y":
            continue
        for z, w in [(k, "y"), ("y", k)]:
            a, b = h[z], h[w]
            for tag, fn in [("lo", min), ("hi", max)]:
                at = fn(b)
                reduce(z + "@" + w + tag, [c for c, t in zip(a, b) if t == at])
        res[k + "*y"] = avg([a * b for a, b in zip(center(v), center(y))])
        order = sorted(range(len(v)), key=v.__getitem__)
        for n in [2, 3, 5]:
            res["y@" + k + str(n)] = avg([y[i] for i in order[:n]])
    for k, v in f.items():
        reduce("feature/" + k, v)
    columns = list(zip(*x))
    signal = center(y)
    for name, fn in [("mean", avg), ("lo", min), ("hi", max)]:
        base = [fn(col) for col in columns]
        rel = [a - b for a, b in zip(q, base)]
        reduce("q-" + name, rel)
        reduce("abs(q-" + name + ")", [abs(t) for t in rel])
        for k, weights in [("y", signal), ("dist", center(h["lift"]))]:
            assoc = [
                avg([(t - b) * w for t, w in zip(col, weights)])
                for col, b in zip(columns, base)
            ]
            vals = [z * v for z, v in zip(assoc, rel)]
            reduce(name + "*" + k, vals)
            reduce(
                name + "*sign/" + k,
                [a * ((b > 0) - (b < 0)) for a, b in zip(rel, assoc)],
            )
    return res


def score(trees, features):
    total = 0
    for tree in trees:
        node = tree
        while isinstance(node, list):
            key, t, a, b = node
            node = a if features[key] <= t else b
        total += node
    return total


def normalize(paid):
    a = min(paid)
    span = max(max(paid) - a, 1e-12)
    return [round(100 * (v - a) / span) for v in paid]


def decide(trees, x, y, qs):
    return max(range(len(qs)), key=lambda j: score(trees, bank(x, y, qs[j])))
