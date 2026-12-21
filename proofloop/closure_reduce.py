"""Erase unused observation programs mechanically after freezing.
No change to the controller or thresholds. No generated code executed directly.
"""

from .closure.blind import *
from time import perf_counter_ns
from statistics import median
from collections import Counter


def reads(n, size):
    return [(a, b) for b in range(n, n + size) for a in range(b)]


def compile_trace(engine):
    bank = engine["operators"]["programs"]
    prev = []
    plan = []
    for t, r in enumerate(engine["rules"]):
        now = [(t, a, b) for a, b in reads(14 + t, len(bank))]
        assert len(now) + len(prev) == r["width"]
        plan.append((now + prev)[r["field"]])
        prev.extend(now)
    return plan


def run_reduced(task, d, rev, engine, plan):
    paid, _ = start(task, d, rev)
    bank = engine["operators"]["programs"]
    cache = {}

    def signal(t, i):
        n = 14 + t
        if i < n:
            return paid[i][1]
        if (t, i) not in cache:
            cache[t, i] = apply(bank[i - n][1], paid[:n], [])[0]
        return cache[t, i]

    path = []
    for s, (r, (t, i, j)) in enumerate(zip(engine["rules"], plan)):
        if t > s:
            raise ValueError("leak")
        x = rankvec(signal(t, i))
        y = rankvec(signal(t, j))
        z = sum(a == b for a, b in zip(x, y)) * 1000 // len(x)
        op = r["left"] if z <= r["value"] else r["right"]
        path.append(op)
        paid.append(task.buy(signal(s, 14 + s + op)))
    return (task.finish(paid), path, [x for y, x in paid[14:]]), len(cache)


def replay(cache, observation=None):
    check()
    engine = read(HOME28 / "induced.json")
    plan = compile_trace(engine)
    _, xy = tables(cache, PANELS, read(HOME28 / "tables.json")["sources"])
    result = {}
    observed = {}
    for tag in ("tables", "bbob", "bits"):
        counts = Counter()
        clocks = defaultdict(list)
        for off in (False, True):
            for _, task, d in groups(tag, xy, off):
                for rev in (False, True):

                    def timed(k, f):
                        a = perf_counter_ns()
                        r = f()
                        clocks[k].append(perf_counter_ns() - a)
                        return r

                    # Alternate order and compare all purchased points, including ties.
                    if counts["runs"] % 4 in (0, 3):
                        full = timed("all", lambda: do(task, d, rev, engine, "learned"))
                        result2, n = timed(
                            "reduced", lambda: run_reduced(task, d, rev, engine, plan)
                        )
                    else:
                        result2, n = timed(
                            "reduced", lambda: run_reduced(task, d, rev, engine, plan)
                        )
                        full = timed("all", lambda: do(task, d, rev, engine, "learned"))
                    if result2 != full:
                        raise ValueError("changed decision")
                    timed("near", lambda: solve("near", task, rev, off, d))
                    counts["runs"] += 1
                    counts["before"] += len(engine["rules"]) * len(
                        engine["operators"]["programs"]
                    )
                    counts["after"] += n
        result[tag] = counts
        observed[tag] = {k: round(median(v) / 1e6, 5) for k, v in clocks.items()}
        print(tag, counts, observed[tag], flush=True)
    put(HOME28 / "reduction.json", dict(plan=plan, spent=result))
    if observation:
        put(observation, observed)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
