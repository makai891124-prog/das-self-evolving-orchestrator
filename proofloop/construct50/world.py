"""One pure point constructor. Only purchased coordinates and pre-probe offers enter."""

from .council import c, HERE
from ..future49 import blind as b
from .. import reserve49, checkpoints49
import numpy as np
from functools import lru_cache
from pathlib import Path
import sys, json, random

read, put, digest, v = b.read, b.put, b.digest, b.v
PANEL = (reserve49, checkpoints49)


@lru_cache(None)
def programs():
    return [p["src"] for p in read(HERE / "filters.json")["programs"]]


def prefix(tape, route):
    state, pay, opts, x = b.init(tape, route)
    pay += (b.w.buy(tape, opts[0]),)
    mid = b.actions(tape, pay, state)[0]
    pay += (b.w.buy(tape, mid[0]),)
    pts = b.last(tape, pay, state, mid)
    # The old reserve is selected without reading the result of purchase 53.
    old = next((p for p in mid if p != mid[0]), None)
    return pay, mid, pts, x, old


def matrix(pay, old):
    y = np.array([q for q, p in pay])
    a = np.asarray([p for q, p in pay])
    best = a[y.argmin()]
    order = y.argsort(kind="stable")
    changed = (a != best).astype(int)
    top = changed[order[:8]].sum(0)
    tail = changed[order[-8:]].sum(0)
    delta = changed[1:] - changed[:-1]
    close = (a[1:] != a[:-1]).sum(1) <= max(1, len(best) // 8)
    direction = (y[:-1] - y[1:] > 1e-9).astype(int) - (y[1:] - y[:-1] > 1e-9).astype(
        int
    )
    evidence = np.clip((direction * close) @ delta, -4, 4)
    flag = int(y[-1] + 1e-9 < y[:-1].min())
    bits = [
        changed[-1],
        np.full(len(best), flag),
        (a[-1] != a[-2]).astype(int),
        ((best if old is None else old) != best).astype(int),
    ]
    base = [top, tail, evidence, *bits]
    pairs = [(tuple(row[:3]), tuple(row[3:])) for row in np.asarray(base).T.tolist()]
    for src in programs():
        base.append([c.execute(src, r, p) for r, p in pairs])
    return best.tolist(), np.asarray(base, dtype=np.int64)


def propose(mat, gene, blocked, default):
    best, table = mat
    k, *weights = gene
    # Never use the last score for filtering in the pre-purchase arm.
    order = np.argsort(-(np.array(weights) @ table), kind="stable").tolist()
    for length in dict.fromkeys([min(k, len(order)), 1, 2, 3]):
        for i in range(len(order)):
            z = best.copy()
            for j in (order + order)[i : i + length]:
                z[j] = -z[j] if z[j] else 0.005
            if tuple(z) not in blocked:
                return tuple(z)
    return default


def construct(pay, mid, old, genes):
    blocked = {p for _, p in pay}
    # Fallback must not depend on the last score (including if no reserve exists).
    backup = next((z for z in mid if z not in blocked), None)

    def family(ledger):
        m = matrix(ledger, old)
        return [propose(m, g, blocked, backup) for g in genes]

    pre = family(pay[:-1])
    post = family(pay)
    assert None not in pre + post
    return pre, post


def judge(tape, pay, points):
    tape.obj.reset()
    floor = v.view(pay)
    used = {p for _, p in pay}
    assert len(used) == len(pay) == 53 and used.isdisjoint(points)
    bank = {z: min(floor, b.w.buy(tape, z)[0]) for z in dict.fromkeys(points)}
    v.query_meter(tape.row, len(bank))
    return [bank[p] for p in points], len(bank)


def geometry(pay, mid, pts, x, old, pre, post):
    # Reserve availability is explicit. Absence falls back to the pre-built point.
    old = old if old is not None else pre
    probe = pay[-1][1]
    best = min(pay, key=lambda x: x[0])[1]

    def dist(u, v):
        return sum(i != j for i, j in zip(u, v))

    obs = b.observe(pay, mid)
    return list(
        map(
            int,
            x[:18]
            + obs
            + [
                len(set(pts)),
                len(set(mid)),
                old == pre,
                post in pts,
                pre == post,
                post == old,
                old in mid,
                post == pts[0],
                len(best),
                dist(best, post),
                dist(best, old),
                dist(best, probe),
                dist(post, probe),
                dist(post, pre),
                dist(post, old),
                dist(pts[0], old),
                dist(pts[0], post),
            ],
        )
    )


def alias(pts):
    ids = {}
    return [ids.setdefault(p, len(ids)) for p in pts]


def menu(pts, x, old, pre, post):
    return [pts[int(x[11] <= 0)], old if old is not None else pre, pre, post, pts[0]]


def measure(tape, route, genes):
    pay, mid, pts, x, old = prefix(tape, route)
    v.query_meter(tape.row, 53 - len(tape.start))
    pre, post = construct(pay, mid, old, genes)
    offers = list(pts) + pre + post
    vals, calls = judge(tape, pay, offers)
    ranks = b.codes(vals)
    a = alias(offers)
    lookup = dict(zip(offers, ranks))
    data = []
    for l, r in zip(pre, post):
        obj = menu(pts, x, old, l, r)
        data.append([geometry(pay, mid, pts, x, old, l, r), [lookup[q] for q in obj]])
    return dict(rows=data, calls=calls, floor=min(ranks[:8]), alias=a)


def batch(job):
    t, phase, genes = job
    panel = PANEL[phase // 2]
    rows = []
    for (_, key, i, j, bare), tape in b.w.episodes(panel, t, phase % 2):
        if key[-1] == "1":
            continue
        for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
            z = measure(tape, route, genes)
            z["id"] = [phase, t, key, i, j, arm]
            rows.append(z)
    return rows
