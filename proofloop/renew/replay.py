"""The paid state, the historical reference and the audit ledger are separate."""

from pathlib import Path
from collections import Counter
from functools import lru_cache
from ..reach.transfer import (
    programs,
    e,
    states,
    streams,
    read,
    put,
    HERE as OLD,
    delta,
    monitor,
)
from ..reach.abstract import future, blank_future, possible, LIMIT
from ..reach_context import project

HERE = Path(__file__).resolve().parent
PRIOR, DESIGNS = programs()
MUTANT = read(OLD / "surgery.json")["source"]
TEST = monitor(read(OLD / "monitor.json"))
MAP = read(OLD / "context.json")["maps"]
FIELDS = "x y a b time maskedTime closed maskedClosed domain".split()
ZERO = (0,) * 4


# Separately address the two clocks. Resetting a clock on a closed branch
# leaves it closed. Resetting all eight coordinates reproduces a cold start.
def edit(state, mask):
    return tuple(0 if mask >> i & 1 else v for i, v in enumerate(state))


def snapshot(row):
    _, _, c, h, v, t, d, *_ = row
    return (*v, t, t, int(c), int(h), d)


def move(src, k, done, t, d, v):
    if done:
        return 0, 1
    j = e.decide(src, *v, t, d, k) if t else k
    return max(j, 0), int(j < 0)


def step(key, state, event):
    src, ref, k = key
    t, r, c, h, _ = state[4:]
    d, b = event
    i, c = move(src, k, c, t, d, state[:4])
    j, h = move(ref, k, h, r, d, ZERO)
    z = b[i]
    v = tuple(x + y for x, y in zip(state, (z.x, z.y, z.a, z.b)))
    return (*v, t + 1, r + 1, c, h, d), delta(z, b[0], b[j]), (i, j)


def histories(cache):
    for tag in ("r", "s", "p", "confirmation"):
        doc = read(OLD / (tag + ".json"))
        group = {}
        for k, info in doc["sources"].items():
            rows = read(
                cache
                / ("context" if tag == "confirmation" else "blind")
                / (k + ".json")
            )["rows"]
            if e.hash_of(rows) != info["trace"]:
                raise ValueError("changed history")
            group[k] = dict(rows=rows, telemetry=doc["telemetry"][k])
        dates = doc.get("cohort", doc.get("original_cohort"))["dates"]
        yield tag, group, dates


def examples(routes, dates=None):
    for u, route in enumerate(routes):
        for v, (s, k, _) in enumerate(DESIGNS):
            n = u * len(DESIGNS) + v
            joint = None
            for row in states(route, s, k):
                p = snapshot(row)
                if row[5] < len(route) and all(
                    TEST(
                        tuple(
                            zip(
                                future(s, p[6], p[:4], p[4], p[8], k),
                                blank_future(s, p[7], p[5], p[8], k),
                            )
                        )
                    )
                ):
                    joint = row[5]
                    yield n, (s, s, k), p, route[joint:]
                    break
            if dates is not None and dates[n][1] != joint:
                raise ValueError((n, joint, dates[n]))


def first_change(key, p, tail):
    for j, event in enumerate(tail, 1):
        p, diff, _ = step(key, p, event)
        if any(diff):
            return j
    return 0


def minimum(bits):
    return sorted(m for m in bits if not any(n != m and n & m == n for n in bits))


def census(cases):
    stats = Counter()
    prime = Counter()
    sample = {}
    changed = Counter()
    for i, key, p, tail in cases:
        memo = {}
        hit = set()
        for mask in range(256):
            q = edit(p, mask)
            if q not in memo:
                memo[q] = first_change(key, q, tail)
            if memo[q]:
                hit.add(mask)
                changed[mask] += 1
        stats["cases"] += 1
        stats["distinct"] += len(memo)
        stats["old"] += int(0 in hit)
        stats["full"] += int(255 in hit)
        stats["full_misses"] += int(255 not in hit and bool(hit))
        stats["interactions_only"] += int(
            bool(hit) and not any(m.bit_count() == 1 for m in hit)
        )
        for m in minimum(hit):
            prime[m] += 1
            sample.setdefault(m, [i, list(p), memo[edit(p, m)]])
        # Independent comparison with the frozen cold-start implementation.
        s, _, k = key
        old = next(
            (
                j
                for j, (a, b) in enumerate(
                    zip(e.act(tail, s, k), e.act(tail, s, k, blank=True)), 1
                )
                if any(delta(a[4], a[5], b[4]))
            ),
            0,
        )
        if old != memo[edit(p, 255)] or 0 in hit:
            raise ValueError("restart mismatch")
    return dict(
        stats=stats,
        prime=prime,
        examples=sample,
        changed=[changed[i] for i in range(256)],
    )
