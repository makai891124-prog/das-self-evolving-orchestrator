"""Online averaged linear routers. All updates are integer additions, with no pickle or GPU loader."""

from .revise import *
from ..predict35 import visible
from itertools import chain


class Online:
    def __init__(self):
        self.raw = Counter()
        self.weights = Counter()
        self.seen = self.updates = 0

    def observe(self, x, y):
        pred = dot(self.weights, x) > 0
        self.seen += 1
        if y and y * dot(self.raw, x) <= 0:
            self.updates += 1
            self.raw.update({k: v * y for k, v in x.items()})
        self.weights.update(self.raw)
        return pred

    def save(self):
        return dict(
            raw=self.raw, weights=self.weights, seen=self.seen, updates=self.updates
        )


def dot(w, x):
    return sum(w.get(k, 0) * v for k, v in x.items())


def expand(vals):
    out = {"bias": 1}
    for k, v in vals.items():
        out[k + "=" + str(int(v))] = 1
    return out


def binning(v):
    return (1 if v >= 0 else -1) * abs(int(v)).bit_length()


def sensor(X, Y, action):
    ranks = order(Y)
    count = sum(len(row) for row in X)
    raw = dict(
        dim=binning(len(X[0])),
        plan=action,
        sat=sum(abs(v) == 1000 for row in X for v in row) * 8 // count,
        zero=sum(v == 0 for row in X for v in row) * 8 // count,
        unique=binning(len(set(chain.from_iterable(X)))),
        best=ranks.index(max(ranks)),
        sign=sum(y >= 0 for y in Y) // 3,
    )
    for i in range(14):
        raw["r" + str(i)] = ranks[i] // 3
    return expand(raw)


def learned(X, Y):
    # Deduplicate observationally identical proposals by recording their ablation too.
    return expand({k: signal(fn(k), X, order([-y for y in Y])) for k in signals()})


@lru_cache(None)
def signals():
    out = {}
    for k, r in read(HERE / "cycles.json").items():
        if k.startswith("signal") and r.get("distinct", 0) > 1:
            out.setdefault(ast.dump(fn(k).body[0]), k)
    return list(out.values())


def context(r, p):
    full = v34.prefix(r, p)
    a = v34.plan(full)["v31"]
    X, Y = full[:2]
    original = sensor(X, Y, a)
    custom = learned(X, Y)
    return a, dict(base=original, generated=custom, joint={**original, **custom})


def conditions(row, trace):
    _, r, pos, x, y = row
    raw = visible(pos, x, y)
    v = {k: binning(i) for k, i in raw.items()}
    v.update(
        after=pos,
        size=binning(len(x.point)),
        support=binning(len(set(x.point + y.point))),
    )
    ranks = order(trace[0] + trace[1])
    for j, z in enumerate(ranks):
        v["history" + str(j)] = z
    return expand(v)


def decisions(tag, cache):
    # Prior receipts are labels. Rebuild features from the prefix and compare each assignment.
    f = policies()[0]
    rows = []
    for batch, off in product([4, 5], [False, True]):
        name = str(batch) + ("_random" if off else "_halton")
        old = read(BASE / (tag + ".json"))[name]["records"]
        n = 0
        for family, u, h, series, _ in new(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            for c, g in enumerate(series):
                for t, r in enumerate(g):
                    v = old[n]
                    a, features = context(r, p)
                    if [family, u, c, t, a] != [
                        v[k] for k in ("family", "u", "c", "t", "action")
                    ]:
                        raise ValueError("alignment")
                    rows.append([name, features, v["delta"]["v31"]])
                    n += 1
        if n != len(old):
            raise ValueError("row count")
        print(tag, name, n, flush=True)
    put(cache / ("policy_" + tag + ".json"), rows)


if __name__ == "__main__":
    decisions(sys.argv[1], Path(sys.argv[2]))
