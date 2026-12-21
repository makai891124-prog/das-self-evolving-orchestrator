"""Bounded foreground revalidation. No work is scheduled by a timer.
Calibration is a post-hoc engineering diagnostic, outside both frozen trials.
"""

from .renew_paths import (
    PANELS,
    Store,
    prove,
    scope,
    possible,
    setup,
    measure,
    observations,
    points,
    recover,
    exact,
    read,
    HERE,
    LIMIT,
    e,
    MUTANT,
    DESIGNS,
    PRIOR,
)
from .renew.boxes import MAX
from .renew.replay import step
from statistics import median
from time import perf_counter_ns
from pathlib import Path
import sys, json

SUPPORTED = {s for s, _, _ in DESIGNS} | {PRIOR[1], MUTANT}


def clear():
    for f in (prove, scope, possible):
        f.cache_clear()


def calibrate(cache):
    table, tree = setup()
    modes = ["eager", "guards", "combined", "trace", "tree", "full"]
    accepted = set(modes)
    report = []
    for tag in PANELS:
        seq = observations(points(*recover(cache, tag)))
        truth = measure(seq, "eager", table, tree)[0]
        times = {mode: [] for mode in modes}
        mistakes = {}
        for j in range(3):
            for mode in modes[2 * j :] + modes[: 2 * j]:
                clear()
                start = perf_counter_ns()
                answers, _ = measure(seq, mode, table, tree)
                times[mode].append(perf_counter_ns() - start)
                mistakes[mode] = sum(a != b for a, b in zip(answers, truth))
                if mistakes[mode]:
                    accepted.discard(mode)
        cost = {m: median(v) for m, v in times.items()}
        choice = min(
            accepted, key=lambda m: (sum(d["ns"][m] for d in report) + cost[m], m)
        )
        report.append(dict(panel=tag, ns=cost, disagreement=mistakes, choice=choice))
        print(json.dumps(report[-1]), flush=True)
    return report[-1]["choice"]


class Session:
    """One fixed environment and shadow. Supply all paid transitions in order.
    Missing events require abandoning the session. Source switches only change
    future actions. Snapshots cannot replace the recorded residual history.
    """

    def __init__(self, mode, context, key, p, balance=(0, 0, 0)):
        if mode not in ("eager", "guards", "combined", "trace", "full"):
            raise ValueError("use a checked proof method")
        self.oracle = Store(mode, *setup())
        self.identity = context, key[1], key[2]
        self.balance = balance
        self.broken = False
        self.retired = False
        self.ticks = 0
        self.change(context, key, p)

    def change(self, context, key, p):
        if self.retired or (context, key[1], key[2]) != self.identity:
            self.retired = True
            return "different"
        if (
            len(p) != 9
            or any(type(x) != int or x < 0 or x > n for x, n in zip(p, MAX))
            or not 0 <= key[2] <= 6
            or type(key[2]) != int
            or any(s not in SUPPORTED for s in key[:2])
        ):
            self.retired = True
            return "unsupported"
        self.key = tuple(key)
        self.state = tuple(p)
        self.settled = self.oracle.ask(self.key, self.state)
        return self.status()

    def status(self):
        if self.retired:
            return "different"
        if self.broken:
            return "refuted"
        return "confirmed" if self.settled else "pending"

    def pay(self, event):
        if self.retired:
            raise ValueError("retired receipt")
        self.retired = True  # Any interrupted or malformed step fails closed.
        d, block = event
        if (
            d not in (self.state[8], self.state[8] + 1)
            or len(block) != 7
            or any(
                any(type(x) != int or x < 0 for x in (v.x, v.y, v.a, v.b))
                for v in block
            )
        ):
            raise ValueError("outside envelope")
        state, diff, actions = step(self.key, self.state, event)
        if self.settled and any(diff):
            raise ValueError("postcondition failed")
        if any(v > n for v, n in zip(state, MAX)):
            raise ValueError("overflow")
        self.broken |= any(diff)
        self.state = state
        self.balance = tuple(a + b for a, b in zip(self.balance, diff, strict=True))
        self.ticks += 1
        self.settled = self.settled or self.oracle.ask(self.key, state)
        self.retired = False
        return self.status(), self.balance, actions


def demonstrate(cache):
    mode = calibrate(cache)
    table, tree = setup()
    seq = observations(points(*recover(cache, "continuation")))
    expected = [exact(k, p) for k, p, _, _ in seq]
    methods = list(
        dict.fromkeys(["eager", mode, read(HERE / "revision.json")["decision"]])
    )
    raw = {m: [] for m in methods}
    for i in range(9):
        j = i % len(methods)
        for m in methods[j:] + methods[:j]:
            clear()
            start = perf_counter_ns()
            predicted, _ = measure(seq, m, table, tree)
            raw[m].append(perf_counter_ns() - start)
            if predicted != expected:
                raise ValueError("regression")
    print(
        json.dumps(
            dict(
                chosen=mode,
                states=len(seq),
                median_ns={m: median(v) for m, v in raw.items()},
            )
        ),
        flush=True,
    )


if __name__ == "__main__":
    demonstrate(Path(sys.argv[1]))
