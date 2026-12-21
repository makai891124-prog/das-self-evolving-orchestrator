"""Post-freeze simplification. Collapse only batches whose successor is
identical for EVERY possible paid history. The original query order remains."""

from .batch_option import (
    DIR,
    DIMS,
    context,
    stream,
    lookup,
    features,
    case,
    scaled,
    read,
    put,
    Path,
    sys,
    product,
)
from functools import lru_cache
from statistics import median
from time import perf_counter_ns, thread_time_ns
from collections import Counter
from math import log1p


@lru_cache(None)
def representatives(n):
    # Each positive bit-length class contributes its two smallest elements
    # where available. Equal-length scores can have either strict order or tie.
    # The previous value only affects the strict-improvement bit.
    yieldable = [(0,) * (n + 1)]
    if n:
        for k in range(20):
            for x in sorted({1 << k, min((2 << k) - 1, (1 << k) + 1)}):
                yieldable.append((0,) * n + (x,))
                if n > 1:
                    yieldable.append((0,) * (n - 1) + (x, x))
    return tuple(yieldable)


@lru_cache(None)
def projected(i, j, axes):
    return tuple(
        sorted(
            {
                tuple(features((0,) * 5, x, y)[a] if a >= 5 else 0 for a in axes)
                for x in representatives(i)
                for y in representatives(j)
            }
        )
    )


def compile_program(p):
    axes = tuple(p["axes"])
    paid = tuple(a for a in axes if a >= 5)
    static = tuple(a for a in axes if a < 5)
    cache = {}

    def build(c):
        # A key includes every pre-payment field that can affect this program.
        anchor = tuple(c[a] for a in static)
        if anchor not in cache:
            forced = {}
            for i in range(7):
                for j in range(6 - i):
                    choices = set()
                    for vals in projected(i, j, paid):
                        f = list(c) + [0] * 7
                        for a, v in zip(paid, vals):
                            f[a] = v
                        choices.add(tuple(lookup(p, i, j, f)))
                    if len(choices) == 1:
                        forced[i, j] = next(iter(choices))
            cache[anchor] = forced
        return cache[anchor]

    return build


def execute(f, design, r, p, compiler=None):
    raw, arms, c = case(f, design, r)
    forced = compiler(c) if compiler else {}
    paid = [[0], [0]]
    best = [min(raw)] * 2
    order = []
    reviews = 0
    while len(order) < 6:
        i, j = [len(z) - 1 for z in paid]
        # Bind the next batch, then advance only through singleton nodes.
        reviews += 1
        a, b = lookup(p, i, j, features(c, *paid))
        purchases = []
        while True:
            purchases += [0] * a + [1] * b
            i += a
            j += b
            if (i, j) not in forced:
                break
            a, b = forced[i, j]
        for arm in purchases:
            v = f(arms[arm][len(paid[arm]) - 1])
            best[arm] = min(best[arm], v)
            paid[arm].append(scaled(raw, best[arm]))
            order.append(arm)
    if len(order) != 6 or f.state.evaluations != 18:
        raise AssertionError("budget")
    return tuple(order), log1p(max(0.0, min(best) - f.optimum.y)), reviews


def verify():
    result = {}
    for off in (False, True):
        for name in ("rule", "redacted"):
            p = read(DIR / (name + ".json"))[str(off)]["primary"]
            compiled = compile_program(p)
            for dims in (DIMS, (3, 20)):
                t = Counter()
                for f, design, r, idx in stream(off, range(6, 16), dims):
                    order, g, old = execute(f, design, r, p)
                    q, h, new = execute(f, design, r, p, compiled)
                    if order != q or g != h or old < new:
                        raise AssertionError("semantic drift")
                    t.update(n=1, before=old, after=new, reduced=int(old > new))
                result[str((off, name, dims))] = dict(t)
                print(off, name, dims, t, flush=True)
    put(Path(__file__).with_suffix(".json"), result)


def timing(target):
    # Re-run every new-dimension task of the affected condition. Prefix
    # and objective cost included. Explicit cold construction cost separate.
    p = read(DIR / "rule.json")["True"]["primary"]
    z = perf_counter_ns()
    compiler = compile_program(p)
    jobs = list(stream(True, range(6, 16), (3, 20)))
    for f, design, r, idx in jobs:
        _, _, c = case(f, design, r)
        compiler(c)
    prep = perf_counter_ns() - z
    results = {}
    for k in range(8):
        for name in ("old", "compiled") if k % 2 == 0 else ("compiled", "old"):
            mem = None if name == "old" else compiler
            a = perf_counter_ns()
            t = thread_time_ns()
            y = [execute(f, design, r, p, mem) for f, design, r, idx in jobs]
            ns = thread_time_ns() - t
            wall = perf_counter_ns() - a
            results.setdefault(name, []).append([ns, wall])
    print(
        {k: [median(t) / 1e6 for t in zip(*v)] for k, v in results.items()}, flush=True
    )
    put(
        target,
        dict(
            setup_including_problem_generation=prep,
            units="thread_ns, wall_ns",
            runs=results,
        ),
    )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        verify()
    else:
        timing(Path(sys.argv[1]))
