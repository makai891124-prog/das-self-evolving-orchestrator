"""Learn an action from the observed frame. Only the training loop has access to outcomes."""

from .evidence import *
import numpy as np


@lru_cache(None)
def ops():
    (k, f), (m, g) = models()
    source = read(ROOT32 / "code.json")
    return f, g, decode(source["signal0"]["text"], "signal")


def feature(z, p):
    v = transform(ops()[0], z)
    if p[0] == "display":
        show, dim = operators()
        x = transform(show, v)
        i = p[1]
        return observable(dim, x[i:-1] + x[:i] + x[-1:])
    if p[0] == "slot":
        return v[p[1]]
    if p[0] == "difference":
        return observable(ops()[2], [v[p[1]], v[p[2]]])
    return 0


def act(m, z):
    a = feature(z, m["axis"])
    return m["left"] if a <= m["cut"] else m["right"]


def gain(old, new):
    d = diff(new, old)
    return int(gate(0, d, 1, 0, 18, 18)) - int(gate(d, 0, 0, 1, 18, 18))


def axes(zs):
    encode, _, sub = ops()
    code = [transform(encode, z) for z in zs]
    # Only use the fast path after checking it over the finite training alphabet.
    if any(observable(sub, [a, b]) != a - b for a, b in product(range(15), repeat=2)):
        raise ValueError("delta")
    m = np.array(code, dtype=np.int64)
    for i in range(15):
        yield ["slot", i], m[:, i]
    for i in range(15):
        for j in range(i):
            yield ["difference", i, j], m[:, i] - m[:, j]


@lru_cache(None)
def operators():
    c = read(ROOT32 / "composition.json")
    return decode(c["trials"][c["chosen"]]["program"], "display"), decode(
        read(ROOT32 / "roles.json")["axis0"]["text"], "dimension"
    )


def rotations(zs):
    show, dim = operators()
    code = [transform(show, transform(ops()[0], z)) for z in zs]
    for i in range(14):
        yield ["display", i], np.array(
            [observable(dim, x[i:-1] + x[:i] + x[-1:]) for x in code]
        )


def train(second=False):
    rr = rows()
    z = histories()
    f = ops()[0]
    if any(transform(f, q) != order(q) for q in z):
        raise ValueError("representation")
    orig = [route(candidate(), r["x"], r["base"]) for r in rr]
    # A fixed action, not the opponent preferred by a proposal, provides all targets.
    y = np.array([[gain(r["loss"][a], x) for x in r["loss"]] for a, r in zip(orig, rr)])
    if y.tolist() != [
        [diff(x, r["loss"][a]) for x in r["loss"]] for a, r in zip(orig, rr)
    ]:
        raise ValueError("equal-cost mismatch")
    names = sorted({r["domain"] for r in rr})
    tests = [np.array([r["domain"] == name for r in rr]) for name in names]
    pool = []
    attempted = set()
    for axis, vals in [
        (["constant"], np.zeros(len(z), dtype=int)),
        *(rotations(z) if second else axes(z)),
    ]:
        for cut in sorted(set(map(int, vals))):
            left = vals <= cut
            bits = np.packbits(left).tobytes()
            if bits in attempted:
                continue
            attempted.add(bits)

            def estimate(which):
                return [int(y[which & mask].sum(0).argmax()) for mask in [left, ~left]]

            def apply(pair):
                return np.where(left, pair[0], pair[1])

            amounts = []
            for test in tests:
                a = apply(estimate(~test))
                amounts.append(int(y[np.arange(len(y)), a][test].sum()))
            w = [s / int(test.sum()) for s, test in zip(amounts, tests)]
            a, b = estimate(np.ones(len(z), dtype=bool))
            pool.append(
                dict(
                    axis=axis,
                    cut=cut,
                    left=a,
                    right=b,
                    held=amounts,
                    worst=round(min(w), 9),
                    macro=round(mean(w), 9),
                )
            )
    pool.sort(
        key=lambda r: (-r["worst"], -r["macro"], len(r["axis"]), r["axis"], r["cut"])
    )
    winner = pool[0]
    removal = next(
        r
        for r in pool
        if (r["axis"] == ["display", 0] if second else r["axis"][0] == "slot")
    )
    const = next(r for r in pool if r["axis"][0] == "constant")
    evaluation = {}
    for label, r in (("new", winner), ("slot", removal), ("constant", const)):
        picks = [act(r, q) for q in z]
        evaluation[label] = dict(
            policy=r,
            use=Counter(picks),
            development=Counter(int(y[i, a]) for i, a in enumerate(picks)),
        )
    print(len(pool), evaluation, flush=True)
    put(
        ROOT32 / ("ordered.json" if second else "policy.json"),
        dict(attempts=len(pool), domains=names, selected=evaluation, leading=pool[:8]),
    )


if __name__ == "__main__":
    train(len(sys.argv) > 1)
