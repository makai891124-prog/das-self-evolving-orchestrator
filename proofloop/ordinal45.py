"""Audit paid prefixes only. No v45 outcome files, tail queries or policy updates.

A pair shares its objective instance, design and search seed. 'start' is the
ordered, deduplicated physical prefix from the two v37 runs. 'paid49' includes
the subsequent search up to and including query 49. Law codes are those of v42.
"""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import os
import json


def audit(job):
    from .restore45.world import early, episodes, signs, v
    from . import reserve44, panels45

    name, tag, batch = job
    panel = reserve44 if name == "v44b" else panels45
    totals = {}
    previous = None
    for idx, tape in episodes(panel, tag, batch):
        t, key, i, j, bare = idx
        arm = ("main", "bare")[bare]
        mode = ("native", "mirror")[int(key[-1])]
        data = totals.setdefault(
            mode, {k: Counter() for k in ("main", "bare", "pairs")}
        )
        stats = data[arm]
        start = tuple(x for y, x in tape.start)
        paid, n, law, _ = early(tape, bare)
        v.query_meter(tape.row, 49 - len(start))
        path = tuple(x for y, x in paid)
        assert path[: len(start)] == start and len(path) == len(set(path)) == 49
        assert len(start) < n < 49 and law in range(4)
        incumbent = v.view(paid[:n])
        r = signs(paid, n)
        # Compare each trial to the same frozen checkpoint, never a running minimum.
        direct = [v.diff(y, incumbent) for y, x in paid[n:]]
        ranked = [int(z < 0) - int(z > 0) for z in r]
        bad = sum(a != b for a, b in zip(direct, ranked, strict=True))
        switched = sum((a > 0) != (b > 0) for a, b in zip(direct, ranked, strict=True))
        stats.update(
            episodes=1,
            start_calls=len(start),
            trials=len(r),
            improved_direct=direct.count(1),
            improved_rank=ranked.count(1),
            trinary_mismatch=bad,
            gain_mismatch=switched,
            gain_mismatch_episodes=int(bool(switched)),
            eligible_mismatch=int((1 in direct) != (1 in ranked)),
            eligible=int(1 in ranked),
        )
        for k in range(4):
            stats[f"law_{k}"] += int(law == k)
            stats[f"eligible_law_{k}"] += int(law == k and 1 in ranked)
        if not bare:
            assert previous is None
            previous = idx[:-1], tape.seed, tape.obj, start, path, law, n
        else:
            key0, seed0, obj0, a, full, last, checkpoint = previous
            assert key0 == idx[:-1] and seed0 == tape.seed and obj0 is tape.obj
            previous = None
            data["pairs"].update(
                pairs=1,
                start_changed=int(a != start),
                start_set_changed=int(set(a) != set(start)),
                start_length_changed=int(len(a) != len(start)),
                checkpoint_time_changed=int(checkpoint != n),
                paid49_changed=int(full != path),
                paid49_set_changed=int(set(full) != set(path)),
                paid49_changed_same_start=int(a == start and full != path),
                law_changed=int(last != law),
                law_changed_same_start=int(last != law and a == start),
            )
    assert previous is None
    for d in totals.values():
        assert (
            d["pairs"]["pairs"]
            == d["main"]["episodes"]
            == d["bare"]["episodes"]
            == panel.SIZES[tag] * 8
        )
    return name, totals


def combine(groups):
    total = {k: Counter() for k in ("main", "bare", "pairs")}
    for group in groups:
        for k, c in total.items():
            c.update(group[k])
    return {k: dict(c) for k, c in total.items()}


def run():
    from .restore45.world import reserve44
    from . import panels45

    panels = {"v44b": reserve44, "v45": panels45}
    jobs = [
        (name, tag, batch)
        for name, panel in panels.items()
        for tag in panel.SIZES
        for batch in (0, 1)
    ]
    rows = []
    with ProcessPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        for i, row in enumerate(pool.map(audit, jobs), 1):
            rows.append(row)
            print("ordinal", i, len(jobs), flush=True)
    report = {}
    for name in panels:
        part = [d for task, d in rows if name == task]
        entries = {
            m: combine(d[m] for d in part if m in d) for m in ("native", "mirror")
        }
        entries["all"] = combine(entries.values())
        report[name] = entries
    assert report["v44b"]["all"]["pairs"]["pairs"] == 960
    assert report["v45"]["all"]["pairs"]["pairs"] == 1504
    return report


if __name__ == "__main__":
    for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[var] = "1"
    result = run()
    target = Path(__file__).with_suffix(".json")
    if not target.exists():
        target.write_bytes(
            (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
        )
    assert json.loads(target.read_text(encoding="utf8")) == result
    for name, r in result.items():
        print(name, r["all"])
