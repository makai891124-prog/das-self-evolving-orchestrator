"""Deterministic target-local execution. A hit is free only for a point already evaluated on the same instance."""

from .audit import *
from random import Random


def key(tag, x):
    return tuple(5 if v >= 0 else -5 for v in x) if tag != "bbob" else tuple(x)


class Meter:
    def __init__(self, r):
        self.tag, self.obj = r[0], r[3]
        self.obj.reset()
        self.seen = {}
        self.calls = 0

    def reset(self):
        self.logical = 0

    def arms(self, *args):
        return self.obj.arms(*args)

    def buy(self, q):
        self.logical += 1
        x = key(self.tag, q)
        if x not in self.seen:
            y, z = self.obj.buy(list(q))
            if tuple(z) != x or not np.isfinite(y):
                raise ValueError("adapter")
            self.seen[x] = y
            self.calls += 1
        return self.seen[x], list(x)

    def finish(self, paid):
        assert self.logical == len(paid) == 18
        return min(y for y, x in paid)


def base(f, p, rows, model, check=False):
    m = Meter(rows[0])
    prefixes = []
    for r in rows:
        assert r[3] is m.obj or (
            isinstance(m.obj, Mirror)
            and isinstance(r[3], Mirror)
            and r[3].obj is m.obj.obj
            and r[3].reverse == m.obj.reverse
        )
        val = v37.serve(f, (*r[:3], m, *r[4:]), p, model)[0]
        if check:
            _, _, log = trajectory(f, r, p, model)
            assert val == min(y for y, x in log) and all(
                m.seen[tuple(x)] == y for y, x in log
            )
        assert m.calls == len(m.seen)
        prefixes.append(tuple((v, k) for k, v in m.seen.items()))
    return prefixes


def view(archive):
    return min(y for y, x in archive)


def seeds(d, seed, n):
    r = Random(seed)
    return [tuple(r.randrange(-1000, 1001) for _ in range(d)) for _ in range(n)]


def propose(fn, archive, rand, t, tag, perm=None):
    idx = sorted(range(len(archive)), key=lambda i: archive[i][0])
    if perm is not None:
        idx = remap(perm, idx, [y for y, x in archive])
    b = archive[idx[0]][1]
    if fn == "random":
        return key(tag, [x / 200 for x in rand])
    if fn == "near":
        j = max(range(len(rand)), key=lambda i: abs(rand[i]))
        if tag != "bbob":
            return tuple(-v if i == j else v for i, v in enumerate(b))
        return tuple(max(-5, min(5, v + x / 1000)) for v, x in zip(b, rand))
    u = archive[idx[1 + t % min(5, len(idx) - 1)]][1]
    v = archive[-1][1]
    result = interpret(fn, rankvec(b), rankvec(u), rankvec(v), list(rand), t)
    if (
        type(result) != list
        or len(result) != len(b)
        or any(type(x) != int for x in result)
    ):
        raise ValueError("bad coordinates")
    return key(tag, [max(-1000, min(1000, x)) / 200 for x in result])


def remap(fn, idx, scores):
    y = interpret(fn, order(scores))
    if type(y) != list or len(y) != len(idx) or not all(type(k) == int for k in y):
        raise ValueError("bad ranks")
    return sorted(range(len(idx)), key=lambda i: y[i])


def extend(r, start, fn, seed, limit=54, mode="update", perm=None):
    # The immutable counterfactual prefix has already been paid for.
    task = r[3]
    task.reset()
    archive = list(start)
    n = len(archive)
    seen = {x for y, x in start}
    assert len(seen) == n <= limit
    count = 0
    fallback = 0
    direct = 0
    winner = 0
    first_generated = None
    for t, rand in enumerate(seeds(len(start[0][1]), seed, limit - n)):
        source = start if mode == "frozen" else archive
        x = propose(fn, source, rand, t, r[0], perm)
        proposed = x not in seen
        if not proposed:
            fallback += 1
            x = propose("random", source, rand, t, r[0])
            for retry in range(12):
                if x not in seen:
                    break
                extra = seeds(len(rand), seed + 91000 + 100 * t + retry, 1)[0]
                x = propose("random", source, extra, t, r[0])
        if x in seen:
            raise ValueError("duplicate")
        y, z = task.buy(list(x))
        assert tuple(z) == x
        count += 1
        if proposed and first_generated is None:
            first_generated = t
        if y < view(archive) - 1e-9:
            direct += int(proposed)
            winner = 1 if proposed else -1
        seen.add(x)
        archive.append((y, x))
    if n + count != limit or len(seen) != limit:
        raise ValueError("cost")
    return tuple(archive), dict(
        extra=count,
        fallback=fallback,
        improvements=direct,
        winner=winner,
        first=-1 if first_generated is None else first_generated,
    )


def development():
    for tag, i, u, f, p, rows in training_cases(0, False, False, 5):
        yield rows[0], base(f, p, rows, fixed(), True), 391000 + 100 * i + u


def counter(fn, dev):
    c = Counter()
    for r, start, seed in dev:
        block = start[-1]
        i = sorted(range(len(block)), key=lambda j: block[j][0])
        j = remap(fn, i, [y for y, x in block])
        c.update(
            tasks=1,
            order_change=int(i != j),
            best_change=int(i[0] != j[0]),
            distinct=len(set(j)),
        )
    return c


def probe(fn, dev):
    c = Counter()
    sectors = Counter()
    for r, start, seed in dev:
        a, cost = extend(r, start[1], fn, seed)
        f, _ = extend(r, start[1], fn, seed, mode="frozen")
        g, _ = extend(r, start[1], "random", seed)
        d = diff(view(a), view(start[2]))
        sectors[r[0]] += d
        c.update(
            jobs=1,
            net=d,
            feedback=diff(view(a), view(f)),
            random=diff(view(a), view(g)),
            **{k: cost[k] for k in ("extra", "fallback", "improvements")}
        )
    return dict(metrics=c, domains=sectors)
