"""Restore the missing continuation branches. Never count a truncated branch as a tie."""

from pathlib import Path
import json, sys
from hashlib import sha256
from ..observe.tables import P, R, load
from ..observe.trial import worker, advance, sample, scenario, draws
from .ledger import OLD, HERE, put, read, replay


def tapes(X, y, n, seed):
    z = scenario((X, y), 0, 18, 8)[0]
    Z = z.tolist()
    for b in [1, -1]:
        target = b * y
        vals = target.tolist()
        for i in range(n // 2):
            _, _, ids, orders, k = scenario((X, target), seed + i, 18, 8)
            yield (Z, vals, ids, orders, k), (z, target, ids, orders, k)


def curve(y, path):
    return [sample(y, path[:j])[0] for j in [12, 15, 18]]


def rebuild(folder, tag):
    if replay(folder) != read(HERE / "ledger.json"):
        raise ValueError("prior summary mismatch")
    doc = read(OLD / (tag + ".json"))
    old = read(folder / (tag + "-episodes.json"))
    result = {}
    with worker() as (send, sign):
        for name in doc["order"]:
            data, pin = load(name, folder, doc["pins"][name])
            seed = 6148920 if tag == "r" else 1806100
            rows = []
            for (case, ref), record in zip(
                tapes(*data, len(old[name]), seed), old[name], strict=True
            ):
                z, y, start, orders, n = case
                path = advance(send, case, "final", start, 18)
                prefix = path[:12]
                if sample(y, path[:15]) != record["final"]:
                    raise ValueError("selection drift")
                count = record["learned"][1]
                for a in ["learned", "swap"]:
                    if sample(y, path[: record[a][1]]) != record[a]:
                        raise ValueError("old trajectory mismatch")
                row = dict(prefix=prefix, own=curve(y, path), count=count)
                for kind in ["both", "knn"]:
                    _, p, _ = draws((ref[0], ref[1], prefix, orders[8:], n), kind)
                    if sample(y, p[:count]) != record["on_" + kind]:
                        raise ValueError("old switch changed")
                    row[kind] = curve(y, p)
                rows.append(row)
            result[name] = rows
            print(name, len(rows), flush=True)
    return result


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    key = sys.argv[2]
    result = rebuild(folder, key)
    target = Path(sys.argv[3])
    target.mkdir(exist_ok=True, parents=True)
    put(target / ("restored-" + key + ".json"), result)
    print(key, "restored")
