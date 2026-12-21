"""Development-only repair audit. Former holdouts are training material now."""

from pathlib import Path
import json, sys
from hashlib import sha256
from .observe.journal import read, put, failures, devdata, HERE
from .observe.trial import advance, worker, sample, scenario


def replay(folder):
    if failures(folder) != read(HERE / "failures.json"):
        raise ValueError("wrong earlier traces")
    old = read(folder / "tables/trajectories.json")
    names = read(HERE.parent / "value/review.json")["isolated"]["before"]["regressions"]
    result = {}
    with worker() as (send, sign):
        for name, (X, y) in devdata(folder):
            if name not in names:
                continue
            z = scenario((X, y), 0, 18, 8)[0].tolist()
            totals = []
            for side in (0, 1):
                stats = dict(
                    initial=0, previous=0, final=0, prefix=0, blind=0, null=0, count=32
                )
                for i in range(side, 64, 2):
                    target = y * (-1 if i % 2 else 1)
                    _, _, start, orders, n = scenario((X, target), 915702 + i, 18, 8)
                    case = z, target.tolist(), start, orders, n
                    stats["initial"] += old[name][i]["before"][0]
                    for mode in ("previous", "final", "prefix", "blind", "null"):
                        ids = advance(send, case, mode, start, 18)
                        score = sample(case[1], ids)
                        if mode == "previous":
                            raw = old[name][i]["off"]
                            if (
                                score[:2] != raw[:2]
                                or sha256(str(ids).encode()).hexdigest()[:24] != raw[2]
                            ):
                                raise ValueError("replay drift")
                        stats[mode] += score[0]
                totals.append(stats)
            result[name] = totals
            print(name, totals, flush=True)
    return result


if __name__ == "__main__":
    put(HERE / "old_domains.json", replay(Path(sys.argv[1])))
