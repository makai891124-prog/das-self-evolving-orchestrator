"""An execution at a time. At most six irreversible calls per task.
Implement the training lattice separately from the live policy."""

from ..decision.blind import (
    e,
    read,
    put,
    acquire,
    PANELS,
    patch,
    request,
    seal2,
    HERE as PREVIOUS,
)
from ..effects.source import sample_pairs
from pathlib import Path
from collections import Counter
from hashlib import sha256
from itertools import product
from dataclasses import dataclass
from random import Random
from statistics import median
import sys, json, time
import numpy as np

HOME = Path(__file__).resolve().parent
# Both numbers refer to the historical job registry. A fresh two-arm
# comparison supplements the original v25 pair, which can resolve to aliases.
JOBS = {"23": e.JOBS[23], "pair": ["all", "field4", "on", False], "14": e.JOBS[14]}
ARMS = ("field0", "field4", "field10", "own", "random", "both", "knn")
LABELS = "left_calls right_calls left_any right_any leader last_left last_right left_identity right_identity left_room right_room left_scale right_scale".split()


@dataclass(frozen=True)
class Task:
    a: str
    b: str
    pa: int
    pb: int
    ceiling: int
    x: list
    y: list
    u: list
    v: list


def tasks(group, job, off, cap):
    for table in group.values():
        price = {k: t[2] for k, t in table["telemetry"]["actions"].items()}
        for row in table["rows"]:
            a, b = e.resolve(row, JOBS[job], off)
            if off and (a not in e.LOCAL or b not in e.LOCAL):
                raise ValueError("outside tools")
            costs = (price[a], price[b], 6 * price["field4"]) if cap else (1, 1, 6)
            u, x = row[2][a]
            v, y = row[2][b]
            if u[0] != v[0] or x[0] or y[0]:
                raise ValueError("wrong root")
            yield Task(a, b, *costs, x, y, u, v)


def at(t, i, j):
    r = 6 - i - j
    budget = t.ceiling - i * t.pa - j * t.pb
    l = min(r, budget // t.pa)
    m = min(r, budget // t.pb)
    return l, m


def signal(t, i, j, l, m):
    x, y = t.x[i], t.y[j]
    return (
        i,
        j,
        int(x > 0),
        int(y > 0),
        int(x > y) - int(y > x) + 1,
        int(i > 0 and x > t.x[i - 1]),
        int(j > 0 and y > t.y[j - 1]),
        ARMS.index(t.a),
        ARMS.index(t.b),
        l,
        m,
        x.bit_length(),
        y.bit_length(),
    )


def category(f, axes, l, m):
    # Feasibility and total number already spent remain as physical state.
    k = int(l > 0) + 2 * int(m > 0)
    for h in axes:
        k = k * 32 + f[h]
    return k


def same(t):
    return (min(6, t.ceiling // t.pa), 0)


def price(t, i, j):
    return i * t.pa + j * t.pb


def value(t, i, j):
    if min(i, j) < 0 or i + j > 6 or price(t, i, j) > t.ceiling:
        raise ValueError("budget")
    return min(t.u[i], t.v[j])


def run(t, policy, erase=False, log=None):
    if t.a == t.b:
        return (*same(t), 0, 0, 0)
    i = j = turns = flips = paid = 0
    prev = None
    while True:
        l, m = at(t, i, j)
        if max(l, m) <= 0:
            break
        f = signal(t, i, j, l, m)
        if erase:
            f = (i, j, 0, 0, 1, 0, 0, *f[7:11], 0, 0)
        act = lookup(policy, i + j, f, l, m)
        if (act % 2 == 0 and not l) or (act % 2 and not m):
            raise ValueError("infeasible")
        turns += 1
        flips += int(prev is not None and prev != act % 2)
        prev = act % 2
        if log is not None:
            log.append((i, j, act))
        if act < 2:
            i += l if act == 0 else 0
            j += m if act == 1 else 0
            break
        if act == 2:
            i += 1
        else:
            j += 1
        paid += 1
    return i, j, turns, flips, paid


def lookup(policy, level, f, l, m):
    if policy == "greedy":
        if not f[0] and l:
            return 2
        if not f[1] and m:
            return 3
        return 2 if l and (not m or f[4] >= 1) else 3
    layer = policy[level]
    key = category(f, layer["axes"], l, m)
    return layer["map"].get(str(key), layer["fallback"][int(l > 0) + 2 * int(m > 0)])


def lattice(data):
    board = {}
    n = len(data)
    for s in range(7):
        for i in range(s + 1):
            j = s - i
            fields = []
            valid = []
            ends = []
            mask = []
            for t in data:
                l, m = at(t, i, j)
                feasible = min(l, m) >= 0
                l = max(l, 0)
                m = max(m, 0)
                possible = int(l > 0) + 2 * int(m > 0)
                mask.append(possible)
                valid.append(feasible and possible > 0)
                fields.append(signal(t, i, j, l, m))
                ends.append(
                    [
                        min(t.u[i + l], t.v[j]),
                        min(t.u[i], t.v[j + m]),
                        min(t.u[i], t.v[j]),
                    ]
                )
            board[i, j] = (
                np.array(fields, dtype=np.int64).T,
                np.array(valid),
                np.array(ends, dtype=np.int64).T,
                np.array(mask),
            )
    return board


def build(board, axes):
    # Backward empirical policy improvement. At each spent budget compare
    # spending all affordable calls on either arm against paying just one
    # call and running the policy inferred for the next level.
    layers = [None] * 6
    future = {}
    for s in range(6, -1, -1):
        group = [(i, s - i) for i in range(s + 1)]
        for cell in group:
            future[cell] = board[cell][2][2].copy()
        if s == 6:
            continue
        keys = []
        charges = []
        legal = []
        widths = []
        for i, j in group:
            z, ok, c, mask = board[i, j]
            code = mask.copy()
            for f in axes:
                code = code * 32 + z[f]
            cost = np.stack((c[0], c[1], future[i + 1, j], future[i, j + 1]))
            # An impossible arm cannot win even with an arbitrarily bad real arm.
            cost[::2, mask & 1 == 0] = 1000001
            cost[1::2, mask & 2 == 0] = 1000001
            keys.append(code[ok])
            charges.append(cost[:, ok])
            legal.append(mask[ok])
            widths.append(int(ok.sum()))
        keys = np.concatenate(keys)
        cost = np.concatenate(charges, 1)
        legal = np.concatenate(legal)

        def choices(raw):
            uniq, inv = np.unique(raw, return_inverse=True)
            scores = np.stack(
                [np.bincount(inv, weights=row, minlength=len(uniq)) for row in cost]
            )
            win = np.argmin(scores, axis=0)
            return {str(k): int(w) for k, w in zip(uniq, win)}, win[inv]

        lookup_, win = choices(keys)
        alt, _ = choices(legal)
        fallback = [0, 0, 1, 0]
        for k, v in alt.items():
            fallback[int(k)] = v
        layer = dict(axes=list(axes), map=lookup_, fallback=fallback)
        layers[s] = layer
        actual = cost[win, np.arange(len(win))]
        cursor = 0
        for cell, width in zip(group, widths):
            future[cell][board[cell][1]] = actual[cursor : cursor + width]
            cursor += width
    return layers, int(future[0, 0].sum())
