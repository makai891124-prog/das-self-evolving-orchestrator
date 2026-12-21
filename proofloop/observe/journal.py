"""Replay receipts and reconstruct the minimal, paid stream used by the previous solver."""

import json, hashlib, sys
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def put(path, data):
    data = json.loads(json.dumps(data))
    if path.exists():
        if read(path) != data:
            raise ValueError("changed " + path.name)
        return
    with path.open("x", encoding="utf8", newline="\n") as f:
        json.dump(data, f, indent=1)
        f.write("\n")


def failures(folder):
    review = read(HERE.parent / "value/review.json")
    out = {}
    for receipt, raw, arm, base in [
        ("transfer", "tables/trajectories.json", "off", "before"),
        ("confirmation", "confirm/paired.json", "high", "placebo"),
    ]:
        spec = read(HERE.parent / "value" / (receipt + ".json"))
        if digest(folder / raw) != spec["traces"]:
            raise ValueError("trace mismatch")
        for name, rows in read(folder / raw).items():
            if (
                receipt == "transfer"
                and name not in review["isolated"]["before"]["regressions"]
            ):
                continue
            pairs = [
                [
                    sum(r[base][0] - r[arm][0] for r in rows[b::2]),
                    sum(r[arm][0] == 0 for r in rows[b::2]),
                ]
                for b in (0, 1)
            ]
            out[name] = pairs
    return out


def devdata(folder):
    from ..value.corpora import load
    from ..price_transfer import fetch

    for spec, part, loader in [
        ("transfer", "tables", load),
        ("confirmation", "confirm", fetch),
    ]:
        meta = read(HERE.parent / "value" / (spec + ".json"))
        for key in meta["order"]:
            yield key, loader(key, folder / part, meta["pins"][key])[0]


def capture(folder):
    from ..value.core import scale

    out = []
    for key, (X, y) in devdata(folder):
        import numpy as np

        z = (
            np.rint((X - X.min(0)) * 100 / np.maximum(1e-12, X.max(0) - X.min(0)))
            .astype(int)
            .tolist()
        )
        for b in [1, -1]:
            rng = Random(780205)
            for n in [4, 8, 12, 17]:
                ids = rng.sample(range(len(z)), n + 5)
                paid = ids[:n]
                loss = [float(b * y[i]) for i in paid]
                future = [float(b * y[j]) for j in ids[n:]]
                out.append(
                    (
                        [z[j] for j in paid],
                        [t // 10 for t in scale(loss)],
                        [z[j] for j in ids[n:]],
                        future,
                    )
                )
    return out


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    put(HERE / "failures.json", failures(folder))
    print(len(capture(folder)))
