"""Fit symbolic observations against prospective query gains, without external tool predictions."""

import json, sys
from pathlib import Path
import numpy as np
from .journal import read, put, devdata, HERE
from .features import bank, normalize, decide, certify, ports
from .repair import remedy
from .lab import parse, run, bind
from ..probe.arena import scenario


def cases(data, seed):
    X, y = data
    a, b, c, d, e = scenario((X, y if seed % 2 == 0 else -y), seed, 18, 8)
    return a.tolist(), b.tolist(), c, d, e


def train_rows(data, seed):
    z, y, initial, orders, n = cases(data, seed)
    ids = initial[:]
    for j, order in enumerate(orders):
        pool = [a for a in order if a not in ids][:n]
        if j in [0, 4, 8, 13]:
            x = [[v // 10 for v in z[i]] for i in ids]
            paid = [y[i] for i in ids]
            scaled = normalize(paid)
            values = [y[i] for i in pool]
            span = max(y) - min(y)
            for i in pool:
                # Pairwise ordinal score plus measured gain in the scorer's scale.
                gain = round(100000 * max(0, min(paid) - y[i]) / span)
                rank = sum((u > y[i]) - (u < y[i]) for u in values)
                yield bank(x, scaled, [v // 10 for v in z[i]]), gain, rank
        ids.append(pool[0])


def induce(rows, iterations=20):
    stats, gains, ranks = zip(*rows)
    keys = list(stats[0])
    a = np.array([list(z.values()) for z in stats], dtype=np.int64)
    # Remove constants and behavioral aliases, never select an arbitrary split on a tie.
    seen = set()
    choices = []
    for j, k in enumerate(keys):
        col = a[:, j]
        if col.min() == col.max() or col.tobytes() in seen:
            continue
        seen.add(col.tobytes())
        edges = np.unique(np.sort(col)[[len(col) * i // 16 for i in range(1, 16)]])
        choices.append((k, edges, np.searchsorted(edges, col, side="left")))
    bins = np.array([u for _, _, u in choices], dtype=np.int32).T.copy()
    bins += 17 * np.arange(len(choices), dtype=np.int32)
    # Loss rank and gross improvement are comparable by their measured mean magnitude.
    r = np.array(ranks, dtype=np.int64)
    g = np.array(gains, dtype=np.int64)
    residual = (g - g.mean()) / max(1, g.mean()) + r / max(1, np.abs(r).mean())
    residual = np.rint(np.clip(residual, -4, 12) * 10000).astype(np.int64)
    step = 0

    def split(ids, depth):
        val = residual[ids]
        leaf = round(float(val.sum()) / (len(ids) + 40) * 0.24)
        if depth == 0 or len(ids) < 100:
            return leaf
        codes = bins[ids].ravel()
        width = 17 * len(choices)
        n = np.bincount(codes, minlength=width).reshape(-1, 17).cumsum(1)
        s = (
            np.bincount(codes, weights=np.repeat(val, len(choices)), minlength=width)
            .reshape(-1, 17)
            .cumsum(1)
        )
        gain = s * s / (n + 40) + (val.sum() - s) ** 2 / (len(ids) - n + 40)
        gain[(n < 35) | (len(ids) - n < 35)] = -1
        i, p = np.unravel_index(int(np.argmax(gain)), gain.shape)
        if gain[i, p] <= float(val.sum()) ** 2 / (len(ids) + 40):
            return leaf
        k, edges, u = choices[i]
        left = u[ids] <= p
        return [
            k,
            int(edges[p]),
            split(ids[left], depth - 1),
            split(ids[~left], depth - 1),
        ]

    def apply(t, ids):
        if type(t) == int:
            residual[ids] -= t
            return
        k, v, l, r = t
        m = a[ids, keys.index(k)] <= v
        apply(l, ids[m])
        apply(r, ids[~m])

    forest = []
    for step in range(iterations):
        tree = split(np.arange(len(rows)), 3)
        apply(tree, np.arange(len(rows)))
        forest.append(tree)
    return forest


def rollout(case, trees):
    z, y, initial, orders, n = case
    z = [[t // 10 for t in v] for v in z]
    ids = initial[:]
    for order in orders:
        pool = [a for a in order if a not in ids][:n]
        action = decide(
            trees,
            [z[i] for i in ids],
            normalize([y[i] for i in ids]),
            [z[i] for i in pool],
        )
        ids.append(pool[action])
    return ids


def reg(y, ids):
    return round(100000 * (min(y[i] for i in ids) - min(y)) / (max(y) - min(y)))


def allocate(examples, history):
    # The learner picks the direction and usefulness of a bid by comparing both worlds.
    bids = {}
    for i, (value, diag, _) in enumerate(history["bid"]):
        if value < 0:
            continue
        src = program("bid" + str(i))
        f = parse(src, "bid")
        responses = []
        try:
            for x, y, r in examples:
                a = bind(f, x=x, y=y)
                if type(a) != int:
                    raise ValueError()
                responses.append(a)
        except Exception:
            continue
        bids[i] = responses

    def benefit(v, d):
        total = 0
        for j in range(0, len(v), 2):
            diff = d * (v[j] - v[j + 1])
            a, b = examples[j][2], examples[j + 1][2]
            total += (a[-1] - a[8] if diff < 0 else b[-1] - b[8]) + (
                a[11] + b[11] - a[-1] - b[-1]
            )
        return total

    options = [(benefit(v, d), i, d) for i, v in bids.items() for d in [1, -1]]
    gain, i, d = max(options)
    return dict(bid="bid" + str(i), sign=d, gain=gain, scores=options)


def program(name):
    a = read(HERE / "programs.json")
    a.update(read(HERE / "repair.json"))
    return a[name]["text"]


def train(folder):
    history = remedy(folder)
    data = list(devdata(folder))
    # A history matrix was mistaken for one vector in the first program.
    shape = certify(program("sense0"), ports([[21, 33], [4, 6]], [3, 2], [5, 8]))
    selected = {}
    for k in ["falsify", "cost", "judge", "sense"]:
        j = max(range(len(history[k])), key=lambda i: history[k][i][0])
        selected[k] = k + str(j)
    cost = parse(program(selected["cost"]), "cost")
    rows = []
    rounds = []
    for i, (name, table) in enumerate(data):
        for seed in range(16):
            rows.extend(train_rows(table, 843176 + seed))
        if i in (2, 5, 9, 13):
            trees = induce(rows)
            rounds.append(dict(domains=i + 1, rows=len(rows), trees=trees))
            print("stage", i + 1, len(rows), flush=True)
    examples = []
    prices = []
    for name, table in data:
        for side in (0, 1):
            for j in range(12):
                case = cases(table, 953082 + j * 2 + side)
                z, y = case[:2]
                ids = rollout(case, trees)
                curve = [reg(y, ids[:n]) for n in range(4, 19)]
                prices.append(run(cost, curve))
                examples.append(
                    (
                        [[v // 10 for v in z[t]] for t in ids[:12]],
                        normalize([y[t] for t in ids[:12]]),
                        curve,
                    )
                )
    return dict(
        stages=rounds,
        shape=shape,
        selected=selected,
        budget=allocate(examples, history),
        prices=prices,
        diagnostics={k: [v[0] for v in seq] for k, seq in history.items()},
    )


if __name__ == "__main__":
    put(HERE / "trained.json", train(Path(sys.argv[1])))
