"""Check replay without requiring last-bit equality of cross-platform real-valued objective traces."""

from .scope41 import replay as r
from unittest.mock import patch
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
import json


def portable(tag):
    ids = {}
    original = r.digest

    def log(v):
        h = original(v)
        if type(v) == list:
            # Preserve the original equivalence test. Compare each trace again at eight significant figures.
            ids[h] = original(
                [[float(f"{y:.8g}"), [float(f"{z:.8g}") for z in x]] for y, x in v]
            )
        return h

    with patch.object(r, "digest", log):
        rows = r.revisit(tag)
    return [(item, ids[item["prefix"]]) for item in rows]


def check():
    assert r.last.freeze40() == r.read(r.HOME40 / "seal.json")
    outputs = []
    with ProcessPoolExecutor(max_workers=5) as pool:
        for v in pool.map(portable, r.AREAS):
            outputs.extend(v)
    rows = json.loads(json.dumps([item for item, _ in outputs]))
    path = r.SRC / "portable41.json"
    table = [list(item["idx"]) + [d] for item, d in outputs]
    if path.exists():
        changed = Counter(q[0] for q, v in zip(table, r.read(path)) if q != v)
        print("Portable trace differences", changed, flush=True)
    r.put(path, table)
    old = r.read(r.HOME41 / "losses.json")
    losses = [item for item in rows if item["old"] < 0]
    assert len(old) == len(losses)
    changed = Counter()

    def partition(seq):
        ids = {}
        return [ids.setdefault(x["prefix"], i) for i, x in enumerate(seq)]

    assert partition(old) == partition(losses)
    for x, y in zip(old, losses):
        if x["prefix"] != y["prefix"]:
            changed[x["idx"][0]] += 1
        assert {k: v for k, v in x.items() if k != "prefix"} == {
            k: v for k, v in y.items() if k != "prefix"
        }, (x, y)
    print("Last-bit digest differences by task", changed, flush=True)
    # Recover every recorded statistic and example grouping without replacing the archived raw keys.
    d = r.read(r.HOME41 / "diagnosis.json")
    for field in ("prefix", "features", "simple"):
        groups = {}
        for row in rows:
            if row["winners"]:
                groups.setdefault(row[field], []).append(row)
        blocked = [
            g
            for g in groups.values()
            if not set.intersection(*(set(x["winners"]) for x in g))
        ]
        assert d["collisions"][field] == dict(
            conflicts=len(blocked),
            items=sum(map(len, blocked)),
            losses=sum(x["old"] < 0 for g in blocked for x in g),
            example=[x["idx"] for x in min(blocked, key=len)] if blocked else [],
        )
    print(len(rows), "prefixes,", len(losses), "full decision records agree")


if __name__ == "__main__":
    check()
