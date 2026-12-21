"""Trace the four real action dependencies through the previously frozen policy."""

from ..closure_reduce import *
from pathlib import Path
from collections import Counter
import json

ROOT29 = Path(__file__).resolve().parent


def archive(cache):
    check()
    return tables(cache, PANELS, read(HOME28 / "tables.json")["sources"])[1]


def old(cache):
    xy = archive(cache)
    engine = read(HOME28 / "induced.json")
    plan = compile_trace(engine)
    record = {}
    for tag in ("bits", "bbob", "tables"):
        doc = read(HOME28 / (tag + ".json"))
        for off in [False, True]:
            data = doc[str(off)]
            scores = []
            totals = Counter()
            ops = Counter()
            for _, task, d in groups(tag, xy, off):
                for rev in (False, True):
                    seen = set()
                    raw = []
                    buy = task.buy

                    def observe(x):
                        y, z = buy(x)
                        if len(raw) >= 14:
                            totals["duplicates"] += int(tuple(z) in seen)
                            totals["novel"] += int(tuple(z) not in seen)
                            totals["gain"] += int(y < min(q for q, _ in raw))
                        raw.append((y, z))
                        seen.add(tuple(z))
                        return y, z

                    task.buy = observe
                    try:
                        ((loss, path, points), _) = run_reduced(
                            task, d, rev, engine, plan
                        )
                    finally:
                        task.buy = buy
                    if len(raw) != 18:
                        raise ValueError("budget drift")
                    for j, op in enumerate(path):
                        ops[str(op)] += 1
                    totals["runs"] += 1
                    scores.append(loss)
            if round(mean(scores), 8) != data["total"]["mean"]["learned"]:
                raise ValueError("frozen policy")
            if (
                not all(t == j for j, (t, *_) in enumerate(plan))
                or data["effects"]["no_state_changed_points"]
            ):
                raise ValueError("state dependency")
            record[str((tag, off))] = dict(
                totals=totals,
                operations=ops,
                net_vs_near=round(mean(scores) - data["total"]["mean"]["near"], 7),
            )
            print(tag, off, totals, ops, flush=True)
    put(ROOT29 / "prior.json", dict(reads=plan, counts=record))


if __name__ == "__main__":
    old(Path(sys.argv[1]))
