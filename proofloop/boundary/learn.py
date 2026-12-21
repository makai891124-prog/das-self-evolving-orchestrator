"""Fit and challenge decisions on unseen domains of the development archive."""

from pathlib import Path
import sys
import numpy as np
from .ledger import HERE, read, put
from .archive import summary, programs
from .signals import apply


def learn(rows, arms, depth, price):
    # The only targets are differences between outcomes from identical histories.
    keys = list(rows[0]["z"])
    x = np.asarray([[r["z"][k] for k in keys] for r in rows], dtype=np.int64)
    y = np.asarray([[r["actions"][k][-1] for k in arms] for r in rows], dtype=np.int64)
    gain = np.clip(y[:, 0, None] - y, -price, price)

    def split(ids, d):
        a = gain[ids]
        total = a.sum(0)
        best = int(total.max())
        pick = arms[int(total.argmax())]
        if d == 0 or len(ids) < 80:
            return pick
        minimum = max(28, len(ids) // 7)
        thresholds = None
        for j, k in enumerate(keys):
            idx = ids[x[ids, j].argsort(kind="stable")]
            u = x[idx, j]
            loc = np.where(u[1:] != u[:-1])[0]
            loc = loc[(loc >= minimum - 1) & (loc < len(ids) - minimum)]
            if not len(loc):
                continue
            sums = gain[idx].cumsum(axis=0)[loc]
            net = sums.max(1) + (total - sums).max(1)
            p = int(net.argmax())
            if net[p] > best:
                best = int(net[p])
                cut = int(loc[p] + 1)
                thresholds = (k, int(u[cut - 1]), idx[:cut], idx[cut:])
        if thresholds is None:
            return pick
        k, t, l, r = thresholds
        return [k, t, split(l, d - 1), split(r, d - 1)]

    return split(np.arange(len(rows)), depth)


def compare(tree, rows):
    name = [apply(tree, r["z"]) for r in rows]
    if isinstance(tree, str):
        return sum(r["actions"][tree][2] for r in rows)
    return sum(r["actions"][a][2] for r, a in zip(rows, name))


def select(data, arms):
    # Keep a conditional challenger even when a single method wins validation.
    options = []
    for d, cap in [(0, 100000), (1, 5000), (1, 100000), (2, 5000), (2, 100000)]:
        val = []
        for hold, rows in data.items():
            train = [r for k, v in data.items() if k != hold for r in v]
            tree = learn(train, arms, d, cap)
            val.append(compare(tree, rows) - compare("own", rows))
        options.append(dict(depth=d, clip=cap, loss=sum(val), losses=val))
    full = [r for v in data.values() for r in v]
    best = min(options, key=lambda v: v["loss"])
    candidate = min(options[1:], key=lambda v: v["loss"])

    def make(spec):
        return learn(full, arms, spec["depth"], spec["clip"])

    return dict(
        tree=make(best) if best["loss"] < 0 else "own",
        unvetted=make(best),
        conditional=make(candidate),
        choice=options.index(best),
        validation=options,
    )


def groups(data):
    return [(u, v) for rows in data.values() for u, v in zip(rows[::2], rows[1::2])]


def pairloss(a, b):
    u = a["actions"]["own"]
    v = b["actions"]["own"]
    return [u[1] + v[1], u[2] + v[0], u[0] + v[2]]


def find_bid(data, cap):
    pairs = groups(data)
    outcomes = np.asarray([pairloss(u, v) for u, v in pairs], dtype=np.int64)
    net = np.clip(outcomes[:, 0, None] - outcomes, -cap, cap)
    best = 0
    decision = 0
    for k in pairs[0][0]["z"]:
        a = np.array([u["z"][k] for u, v in pairs])
        b = np.array([v["z"][k] for u, v in pairs])
        for cut in np.unique(
            np.sort(np.r_[a, b])[[len(a) * i // 6 for i in range(1, 12)]]
        ):
            lo = (a <= cut) & (b > cut)
            hi = (a > cut) & (b <= cut)
            if (lo | hi).sum() < 20:
                continue
            for sign in (1, -1):
                score = int(net[lo, sign].sum() + net[hi, -sign].sum())
                if score > best:
                    best = score
                    decision = [k, int(cut), sign, -sign]
    return decision


def assess_bid(tree, data):
    gain = 0
    for u, v in groups(data):
        x, y = apply(tree, u["z"]), apply(tree, v["z"])
        r = pairloss(u, v)
        gain += r[0] - r[0 if x == y else 1 if x > y else 2]
    return gain


def budget(data):
    options = [(0, 0, [])]
    for cap in [3000, 10000, 100000]:
        values = []
        for k in data:
            train = {a: b for a, b in data.items() if a != k}
            tree = find_bid(train, cap)
            values.append(assess_bid(tree, {k: data[k]}))
        options.append((sum(values), cap, values))
    win = max(options, key=lambda a: a[0])
    test = max(options[1:], key=lambda a: a[0])
    return dict(
        tree=find_bid(data, win[1]) if win[1] else 0,
        conditional=find_bid(data, test[1]),
        validation=options,
    )


def fit(folder):
    data = read(folder / "bank.json")
    if summary(data) != read(HERE / "restored.json"):
        raise ValueError("changed bank")
    r = read(HERE.parent / "observe/r.json")["order"]
    p = read(HERE.parent / "observe/p.json")["order"]
    sequence = [k for pair in zip(r, p) for k in pair] + r[len(p) :]
    stages = []
    for n in [4, 8, 11, 14]:
        group = {k: data[k] for k in sequence[:n]}
        local = ["own", "field0", "field4", "field10"]
        stage = dict(
            domains=list(group),
            budget=budget(group),
            off=select(group, local),
            on=select(group, local + ["both", "knn"]),
        )
        print(
            n,
            stage["on"]["tree"],
            stage["off"]["tree"],
            stage["budget"]["tree"],
            flush=True,
        )
        stages.append(stage)
    return dict(stages=stages, experiment=programs())


if __name__ == "__main__":
    put(HERE / "trained.json", fit(Path(sys.argv[1])))
