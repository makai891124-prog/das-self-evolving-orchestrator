"""Single-use projections of a paid trial buffer. Physical clock and duplicate mask never rewind."""

from .create import *
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from .. import review43 as archive
import os, math


@lru_cache(None)
def program(i):
    return next(
        x["code"] for x in read(HERE / "masks.json")["accepted"] if x["index"] == i
    )


def mask(expr, r):
    if not r:
        return ()
    if expr == "all":
        return (1,) * len(r)
    if expr == "none":
        return (0,) * len(r)
    if isinstance(expr, int):
        return apply(program(expr), r)
    op, a, *b = expr
    if op == "flip":
        return mask(a, r[::-1])[::-1]
    if op == "delta":
        return mask(a, tuple(x - y for x, y in zip(r, (0,) + r)))
    if op == "prefix":
        return tuple(mask(a, r[: i + 1])[-1] for i in range(len(r)))
    if op == "invert":
        return mask(a, tuple(-i for i in r))
    x = mask(a, r)
    if op == "not":
        return tuple(1 - i for i in x)
    if op == "shift":
        return x[-1:] + x[:-1]
    y = mask(b[0], r)
    return tuple({"and": i & j, "or": i | j, "xor": i ^ j}[op] for i, j in zip(x, y))


def signs(path, n):
    vals = [v.view(path[:n])] + [y for y, x in path[n:]]
    # Stable integer rank distances with competition ties.
    ranks = [sum(v.diff(y, z) == 1 for y in vals) for z in vals]
    return tuple(k - ranks[0] for k in ranks[1:])


def play_step(ar, paid, brain, law):
    tape = ar.t
    t = len(paid) - ar.size
    seen = {x for y, x in paid}
    opts = [None if z in seen else z for z in tape.menu(brain, t)]
    choice = ar.action(law, brain, t, opts)
    point = opts[choice]
    miss = point is None
    if miss:
        point = tape.replace(paid, t)
    y, z = tape.obj.buy(list(point))
    assert tuple(z) == point and point not in seen and np.isfinite(y)
    return (y, point), int(miss)


def finish(tape, paid, n, fixed, law, keep, reset=True):
    size = len(paid)
    assert len(keep) == size - n
    ar = v.Arena(tape)
    ar.fixed = fixed
    if reset:
        tape.obj.reset()
    real = list(paid)
    work = real[:n] + [s for s, k in zip(real[n:], keep) if k]
    extra = 0
    while len(real) < 54:
        p, k = play_step(ar, real, work, law)
        work.append(p)
        real.append(p)
        extra += k
    v.query_meter(tape.row, 54 - (size if reset else len(tape.start)))
    assert len({x for y, x in real}) == 54
    return tuple(real), extra


def original(tape, bare, saved=None):
    ar = v.Rich(tape)
    path, d = v.deploy(ar, bare)
    n = ar.size + ar.half
    if saved is not None:
        assert all(saved[k] == d[k] for k in ("p", "q", "plan", "raw", "enabled"))
        assert saved["n"] == n
    return path, n, d, ar.fixed


def old(tag, b, sample=False):
    policy = v.policies()[0]
    table = read(v.HERE / f"{tag}{b}.json")
    for key, data in table.items():
        _, off, flip = map(int, key.split("_"))
        if sample and flip:
            continue
        for i, task, seed in v.tasks43.fresh(tag, b, bool(off), bool(flip)):
            prior = v.play(policy, task(0, 0), None, 0, False)[0]
            for j in range(4):
                row = data[4 * i + j]
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                for bare, model in enumerate((v.fixed(), v.BASELINE)):
                    r = row[("main", "bare")[bare]]
                    if sample:
                        if bare or not target(r):
                            continue
                    elif (bare or flip) and (j + b + i) % 4:
                        continue
                    a = v.base(policy, prior, trip, model)[1]
                    v.query_meter(trip[0], len(a))
                    tape = v.Tape(trip[0], a, seed + 800 + j)
                    path, n, d, f = original(tape, bare, r)
                    yield [tag, key, i, j, bare], tape, path, n, d, f, r


def target(r):
    # Witnesses leading to the 222 and 23 figures. Only used in development.
    q = r["q"]

    def free(i):
        return {
            j
            for j in range(4)
            if r["counts"][i]["viable"][j] and not r["fallback"][4 * i + j]
        }

    def expands(i):
        a, b = r["counts"][q], r["counts"][i]
        return (
            free(q) < free(i)
            and b["clean"] > a["clean"]
            and min(b["versus"]) >= 0
            and max(b["versus"]) > 0
        )

    k = r["plan"] // 4
    return any(expands(i) for i in range(4)) or r["delta"]["old"] < 0


# One job per historical panel and domain.
JOBS = [(t, b) for t in archive.SIZES for b in (0, 1)]


def parallel(fn, jobs):
    with ProcessPoolExecutor(max_workers=min(8, os.cpu_count() or 2)) as pool:
        return list(pool.map(fn, jobs))
