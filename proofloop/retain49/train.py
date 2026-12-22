"""Search paid, ordered triples. All three candidate points must exist before the probe."""

from ..future49 import blind as b
from .. import review49
from pathlib import Path
import itertools, sys, json
import numpy as np

HOME = Path(__file__).parent
perms = list(itertools.permutations(range(4)))
NS = 15 + len(b.sources())


def schedule(order, pts):
    kept = []
    for j in perms[order]:
        if all(pts[j] != pts[k] for k in kept):
            kept.append(j)
    return tuple(kept[:3]) if len(kept) >= 3 else ()


def catalog(rows):
    # Counterfactual scores are minima over paid points. Buying a pair in either order
    # has the same value. Verify this separately before using the array.
    y, m, B, x = b.grid(rows)
    mid = np.asarray([r["order"] for r in rows], np.int16)[:, :, 1].reshape(-1, 4, 4)
    arm = b.groups(rows)
    base = np.arange(len(rows))
    suite = []
    for a in range(4):
        ids = mid[:, a, :]
        plans = np.array(
            [[schedule(k, t) or (0, 0, 0) for t in ids] for k in range(len(perms))]
        )
        for order, (probe, l, r) in enumerate(plans.transpose(0, 2, 1)):
            able = l != r

            def pair(p, q):
                j = 4 * a + p
                k = 4 * a + q
                assert np.all(~able | (y[base, j, 4 + q] == y[base, k, 4 + p]))
                return np.where(able, y[base, j, 4 + q], y[:, a * 4, 0])

            left, right, drop = pair(probe, l), pair(probe, r), pair(l, r)
            actual = np.where(B[base, 4 * a + probe], right[:, None], left[:, None])
            tests = [left, right, drop, y[:, 0, 0]]
            score = np.stack([np.sign(o[:, None] - actual) for o in tests], axis=1)
            by = np.zeros((3 * b.D, 4, NS), np.int32)
            np.add.at(by, arm, score)
            suite.append(by)
    return np.stack(suite, axis=0).transpose(1, 2, 0, 3).reshape(3, b.D, 4, -1)


def choose(summary):
    grouped = summary.sum(0)
    pooled = grouped.sum(0)
    trimmed = pooled - np.maximum(0, np.sort(grouped, axis=0)[-2:]).sum(0)
    arm = summary.sum(1).min(0)
    guarantee = np.minimum(arm, trimmed)
    j = np.arange(pooled.shape[-1])
    a, signal = j // (24 * NS), j % NS

    def pick(mask, *keys):
        ids = np.flatnonzero(mask)
        for h in keys:
            ids = ids[h[ids] == h[ids].max()]
        k = int(ids[0])
        return [k // (24 * NS), k // NS % 24, k % NS]

    def best(mask):
        return pick(
            mask, guarantee[:3].min(0), pooled[:3].min(0), guarantee[3], pooled[3]
        )

    return dict(
        active=best(a >= 0),
        open=best(a > 0),
        wait=best(a == 0),
        model=best(signal >= 15),
        removed=best(signal < 15),
        profit=pick(a >= 0, pooled[3], pooled[:3].min(0)),
        plain=pick(a >= 0, pooled[:3].min(0), pooled[3]),
    )


def define(z, program):
    # Select all three locations without reading the response or future point IDs.
    a, k, s = program
    mid = [t[1] for t in z["order"][4 * a : 4 * a + 4]]
    hand = schedule(k, mid)
    if not hand:
        return [4 * a, 0, 0, 0], 32 * a, False
    p, l, r = hand
    return [4 * a + p, s, 4 + l, 4 + r], 8 * (4 * a + l) + 4 + r, True


def summarize(rows, prog):
    stat = np.zeros(7, np.int64)
    counter = []
    for z in rows:
        p, d, ok = define(z, prog)
        t = review49.trial(z, p)
        y = z["scores"]
        alt = [t["zero"], t["one"], d, t["reverse"], 0]
        v = [review49.diff(y[t["index"]], y[k]) for k in alt]
        stat += np.array([ok, t["effective"]] + v)
        if ok and min(v[:3]) < 0 and len(counter) < 3:
            counter.append([z["id"], t["bit"], v])
    return dict(counts=stat.tolist(), counter=counter)


def newdata():
    for tag in review49.TAGS:
        for batch in (0, 1):
            for rows in b.read(b.HERE / f"{tag}{batch}.json").values():
                for z in rows:
                    for arm in b.ARMS:
                        yield z[arm]


def train(folder):
    old = list(b.history(folder))
    old.extend(newdata())
    total = 0
    series = []
    for i in range(10):
        part = [z for z in old if z["id"][0] == i]
        pre = (
            {name: summarize(part, plan) for name, plan in series[-1]["models"].items()}
            if series
            else {}
        )
        total = total + catalog(part)
        models = choose(total)
        print(
            "HOLD49",
            i,
            len(part),
            models["active"],
            pre.get("active", {}).get("counts"),
            flush=True,
        )
        series.append(dict(wave=i, n=len(part), pre=pre, models=models))
    return series


if __name__ == "__main__":
    b.put(HOME / "log.json", train(Path(sys.argv[1])))
