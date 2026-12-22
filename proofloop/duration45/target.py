"""Construct training labels by trying to refute the necessity of ever reopening."""

from .induce import *


def train():
    past = []
    oob = []
    log = []
    theta = 0
    rows = data(None)
    for i in range(5):
        block = [r for r in rows if r[0] == i]
        test = None
        best = None
        if i:
            cases = [
                (idx, [(c, predict(forest, x)) for c, x, _ in opts], w, l)
                for _, idx, opts, w, l in block
            ]
            oob.extend(cases)
            test = grade(cases, theta)
            scores = [grade(oob, t) for t in range(-1, 61)]
            best = max(
                scores,
                key=lambda q: (
                    q["necessary"],
                    q["result"][0] - q["result"][1],
                    -q["actions"],
                    q["theta"],
                ),
            )
            theta = best["theta"]
        # Label only winning intervals for which no non-reopening explanation works.
        past.extend(
            (c, x, int(y > 0 and not w & audit.MONO))
            for _, idx, opts, w, l in block
            for c, x, y in opts
        )
        forest = grow_forest(past, True)
        entry = dict(
            stage=i, test=test, calibration=best, positive=sum(y for c, x, y in past)
        )
        log.append(entry)
        print("LABEL45", i, entry["positive"], test, best, flush=True)
    dest = ROOT / "target.json"
    blob = dict(model=forest, history=log, threshold=theta)
    if not dest.exists():
        dest.write_bytes(
            (json.dumps(blob, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )
    assert blob == read(dest)


if __name__ == "__main__":
    train()
