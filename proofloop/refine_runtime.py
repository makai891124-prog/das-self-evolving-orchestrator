"""Version-scoped joint receipts, and an empirical time frontier for one consumer.
An event source must guarantee the same transition law on every remaining event.
"""

from .refine.engine import entry, step, require
from statistics import median


class Ledger:
    def __init__(self, context, key, state, total=(0, 0, 0)):
        require(key, state)
        self.context = context
        self.ref = key[1:]
        self.total = tuple(total)
        self.lost = False
        self.retired = False
        self.replace(context, key, state)

    def replace(self, context, key, state):
        if self.retired or context != self.context or key[1:] != self.ref:
            self.retired = True
            return "different"
        self.retired = True
        self.key = tuple(key)
        self.state = tuple(state)
        self.fixed = entry("Y", self.key, self.state)
        self.retired = False
        return self.status()

    def status(self):
        if self.retired:
            return "different"
        if self.lost:
            return "refuted"
        return "confirmed" if self.fixed else "pending"

    def accept(self, event):
        if self.retired:
            raise ValueError("stale context")
        self.retired = True
        d, block = event
        if (
            len(block) != 7
            or d not in (self.state[-1], self.state[-1] + 1)
            or block[0].x
            or block[0].a
            or any(
                any(type(y) != int or y < 0 for y in (w.x, w.y, w.a, w.b))
                for w in block
            )
        ):
            raise ValueError("broken transition contract")
        state, diff, actions = step(self.key, self.state, event)
        if self.fixed and any(diff):
            raise ValueError("broken guarantee")
        self.lost |= any(diff)
        self.total = tuple(x + y for x, y in zip(self.total, diff, strict=True))
        self.state = state
        require(self.key, state)
        self.fixed = self.fixed or entry("Y", self.key, state)
        self.retired = False
        return self.status(), self.total, actions


def frontier(report):
    # Late diagnostic on archived clocks. Only the end balance is requested.
    # Baseline starts without loading the new proof family. Each window uses
    # a cold decision cache but shares a single in-memory proof installation.
    cost = median(report["proof_start"])
    out = {}
    for k, m in report["batches"].items():
        walk = median(m["walk"])
        check = median(m["Y"])
        advantage = walk - check
        out[k] = dict(
            walk_ns=walk,
            proof_ns=check,
            start_ns=cost,
            first_profitable_repeat=(
                int(cost // advantage) + 1 if advantage > 0 else None
            ),
        )
    return out
