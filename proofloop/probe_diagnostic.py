"""Post-hoc counterexamples on the frozen second-stage sensor. Does not change selection."""

from pathlib import Path
import sys
from proofloop.reobserve.external import *
from proofloop.probe.arena import run, parse
from collections import Counter
import json

folder = Path(sys.argv[1])
learned = load("selection")["best"]["all"]["tree"]
fn = parse(get("programs")["score.10"], "score")
inter = parse(get("programs")["intervene.8"], "intervene")


def metrics(d, y):
    z = run(inter, y)
    a = [run(fn, row, y) for row in d]
    b = [run(fn, row, z) for row in d]
    diff = [x - r for x, r in zip(a, b)]
    r = max(map(abs, diff))
    return r, max(diff) - min(diff), a.index(max(a)) != b.index(max(b))


def falsify():
    for high in [1000]:
        for side in (20, 50, 100, 200):
            for gap in (25, 50, 100):
                h = [1, side + 1, 2, side + 2]
                d = [[x + j * gap for x in h] for j in range(N)]
                r, w, changed = metrics(d, [0, high, 0, high])
                if r > learned["threshold"] and w == 0 and not changed:
                    return dict(
                        delta=r, relative=w, distances=d, labels=[0, high, 0, high]
                    )
    raise ValueError("no counterexample")


print(falsify())
assert metrics([[1, 101, 2, 102], [201, 301, 202, 302]], [0, 1000, 0, 1000]) == (
    200000,
    0,
    False,
)
result = {}
for key in DATA2:
    (X, y), digest = sheet(key, folder, load("blind")["pins"][key])
    for batch, seq in [
        ("blind", range(920141, 920189)),
        ("replicate", range(2014000, 2014256)),
    ]:
        counts = Counter()
        for i in seq:
            Z, tar, ids, priority, n = scenario(
                (X, y if (i - seq.start) % 2 == 0 else -y), i, CAP, N
            )
            p = Z[ids]
            subset = [j for j in priority[0] if j not in ids][:n]
            d = (
                np.rint(
                    np.sqrt(np.mean((Z[subset, None, :] - p[None, :, :]) ** 2, axis=2))
                )
                .astype(int)
                .tolist()
            )
            a = tar[ids]
            loss = (
                np.rint(1000 * (a - a.min()) / max(1e-12, a.max() - a.min()))
                .astype(int)
                .tolist()
            )
            r, w, changed = metrics(d, loss)
            counts["n"] += 1
            counts["moves"] += int(changed)
            if r > learned["threshold"]:
                counts["high"] += 1
                counts["high_unchanged"] += int(not changed)
        result[batch + "_" + key] = dict(counts)
print(result)
if result != load("sensitivity"):
    raise ValueError("diagnostics drift")
