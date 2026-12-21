"""Preserve the original stress distribution, including its order and billable calls."""

from .ask import *
from ..rejoin.engine import TAGS
from ..rejoin.engine import (
    Counter,
    defaultdict,
    policies,
    step,
    start,
    play,
    rankvec,
    advance,
    initial,
    rollout,
    pair,
    diff,
    order,
    Visit,
    product,
    combinations,
    lru_cache,
    sha256,
    request,
    decode,
    interpret,
    ast,
)
from ..trace_study33 import trace
from itertools import accumulate


def boundaries(f, p, group, switch):
    for j, r in enumerate([group[0], group[1], switch]):
        u = p[0]
        pin, _ = trace(f, r, [u, float("inf")])
        levels = list(dict.fromkeys(list(accumulate((v for v, x in pin), max))[13:17]))
        levels.append(levels[-1] + max(1, abs(levels[-1])))
        runs = [rollout(f, r, [u, v]) for v in levels]
        for k, (a, b) in enumerate(zip(runs, runs[1:])):
            yield j, k, r, a, b, pin


def same_state(x, y):
    return (x.point, x.ceiling, x.paid) == (y.point, y.ceiling, y.paid)


def cases(a, b):
    first = pair(a, b, "audit")["first"]
    for j in range(first, 3):
        x, y = a["states"][j], b["states"][j]
        if not same_state(x, y):
            yield j, x, y


def watch(a, b):
    c = Counter(n=1, changes=int(bool(diff(a["loss"], b["loss"]))))
    if a["queries"] != b["queries"]:
        c["forks"] += 1
    z = list(cases(a, b))
    c["eligible"] += int(bool(z))
    if z and diff(a["loss"], b["loss"]) == 0:
        c["candidate"] += 1
    for j, x, y in z:
        c["opportunities"] += 1
        c["point"] += int(x.point == y.point)
        c["paid"] += int(x.paid == y.paid)
        c["score"] += int(x.ceiling == y.ceiling)
        c["same_suffix"] += int(a["queries"][j + 1 :] == b["queries"][j + 1 :])
        c["same_return"] += int(a["states"][-1].paid == b["states"][-1].paid)
        c["same_rewards"] += int(
            [p.latest for p in a["states"][j + 1 :]]
            == [p.latest for p in b["states"][j + 1 :]]
        )
    return c


def inspect(tag, cache):
    if v34.seal34() != read(v34.HOME / "freeze.json"):
        raise ValueError("old seal")
    old = read(v34.HOME / (tag + ".json"))
    f = policies()[0]
    report = {}
    for batch, off in product([0, 1], [False, True]):
        name = str(batch) + ("_random" if off else "_halton")
        c = Counter()
        errors = 0
        for fam, u, h, series, extra in v34.fresh(tag, batch, off, cache):
            p = play(f, h, None, 0, True)[0]
            for j, k, r, a, b, pin in boundaries(f, p, series[0], series[1][1]):
                c.update(watch(a, b))
                if any(x[:3] == y[:3] for x, y, left in pair(a, b, "old")["events"]):
                    errors += 1
        if [c["n"], errors, 0, 0] != old[name]["prior_stress"]["frozen"]["stats"]:
            raise ValueError("failed replication")
        report[name] = c
    print(tag, sum(report.values(), Counter()), flush=True)
    put(ROOT / ("prior_" + tag + ".json"), report)


if __name__ == "__main__":
    inspect(sys.argv[1], Path(sys.argv[2]))
