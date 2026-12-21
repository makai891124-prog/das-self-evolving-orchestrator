"""Read-only action records from the archived writer and real objectives."""

from .ask import *
from ..continuations.history import (
    Counter,
    defaultdict,
    play,
    step,
    start,
    rankvec,
    diff,
    policies,
    order,
    sha256,
    series32,
    TAGS,
)
from ..continuations.forge import request, decode, interpret
from .. import trace_replica33 as previous, trace_study33 as source
from functools import lru_cache
from itertools import accumulate, combinations, product
from dataclasses import dataclass
import ast


@dataclass
class Visit:
    # Snapshot after an adaptive query. No final objective or future observations.
    point: list
    ceiling: float
    paid: float
    proposal: list
    latest: float


def inputs(a, b, left):
    values = [[v.ceiling, v.paid, v.latest] for v in (a, b)]
    ranks = order(values[0] + values[1])
    return (
        [a.point, *ranks[:2], a.proposal, ranks[2]],
        [b.point, *ranks[3:5], b.proposal, ranks[5]],
        left,
    )


def advance(f, i, m, v, x):
    u, s = m
    rel = 0 if s is None else int(v > s) - int(v < s)
    state, q, _ = step(f, rankvec(x), rel, i, [] if s is None else [u, 0])
    return [state[0], max(v, s) if s is not None else v], q


def initial(f, paid, old):
    m = old or [[], None]
    for t, (y, x) in enumerate(paid):
        m, q = advance(f, t, m, -y, x)
    return m, q


def rollout(f, r, prior, change=None):
    task = r[3]
    paid = start(task, r[4], r[5])[0]
    m, q = initial(f, paid, prior)
    record = max(-y for y, x in paid)
    states = []
    queries = []
    for t in range(4):
        if change is not None and t == change[0]:
            q = [v / 200 for v in change[1]]
        queries.append(tuple(q))
        y, x = task.buy(q)
        paid.append((y, x))
        record = max(record, -y)
        m, q = advance(f, t + 14, m, -y, x)
        states.append(Visit(m[0], m[1], record, q, -y))
    return dict(obs=paid, states=states, queries=queries, loss=task.finish(paid))


def pair(a, b, kind):
    diverge = next((j for j in range(4) if a["queries"][j] != b["queries"][j]), 4)
    z = dict(first=diverge, sign=diff(b["loss"], a["loss"]), kind=kind, events=[])
    for j in range(diverge, 3):
        x, y = a["states"][j], b["states"][j]
        z["events"].append(inputs(x, y, 3 - j))
    return z


def stress(f, prior, group, switched):
    # Repeat the archived challenge verbatim. Never train on new objectives here.
    from ..trace_study33 import trace

    for j, r in enumerate([group[0], group[1], switched]):
        u = prior[0]
        path, _ = trace(f, r, [u, float("inf")])
        levels = list(dict.fromkeys(list(accumulate((v for v, x in path), max))[13:17]))
        levels.append(levels[-1] + max(1, abs(levels[-1])))
        runs = [rollout(f, r, [u, v]) for v in levels]
        for k, (a, b) in enumerate(zip(runs, runs[1:])):
            z = pair(a, b, "old")
            z["miss"] = bool(z["sign"]) and not any(
                levels[k] <= max(-y for y, x in b["obs"][:t]) < levels[k + 1]
                for t in [13, 15]
            )
            yield z


def history(cache, j):
    with override.object(source, "trial", stress):
        rows = previous.population(cache, j)
    k = "b" if j else "a"
    control = read(HOME.parent / ("critical_" + k + "33.json"))["old"]["total"]
    actual = Counter(
        n=len(rows),
        changed=sum(bool(z["sign"]) for z in rows),
        miss=sum(z["miss"] for z in rows),
        forks=sum(z["first"] < 4 for z in rows),
        open=sum(bool(z["events"]) for z in rows),
    )
    if any(actual[t] != control[t] for t in ("n", "changed", "miss")):
        raise ValueError((actual, control))
    print(k, actual, flush=True)
    put(HOME / ("prior_" + k + ".json"), actual)
    put(cache / ("events_" + k + ".json"), rows)


if __name__ == "__main__":
    history(Path(sys.argv[1]), int(sys.argv[2]))
