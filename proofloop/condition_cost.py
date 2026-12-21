"""Post-freeze opportunity cost audit. No retraining or changes to the locked policies."""

from .conditions.blind import *
from statistics import median
from time import perf_counter_ns, process_time_ns


def actual(f, r, prior, judges, trained):
    task = r[3]
    paid, _ = start(task, r[4], r[5])
    x = [rankvec(v) for y, v in paid]
    y = [scalar(y) for y, v in paid]
    m = candidate()
    key = sig(m["keys"], [x, y, *prior])
    if key in m["leaves"]:
        action = m["leaves"][key]
    else:
        k = trained["test"]
        c = occurrences({k: judges[k]}, x, y, prior)[k]
        action = 2 * int((c < trained["cut"]) != trained["reverse"])
    if action not in (0, 2):
        raise ValueError("wrong frozen action")
    state = []
    for t in range(18):
        z, u = paid[t]
        state, q, _ = step(f, rankvec(u), scalar(z), t, state)
        if 13 <= t < 17:
            if t == 13 and action == 2:
                q = [v / 200 for v in prior[0]]
            paid.append(task.buy(q))
    return action, task.finish(paid)


def audit(tag, cache):
    if sealed() != read(ROOT31 / "freeze.json"):
        raise ValueError("seal")
    receipts = read(ROOT31 / (tag + ".json"))
    data = tables(cache, SOURCES, receipts["sources"])[1] if tag == "tables" else {}
    f = policies()[0]
    judges = tests()
    trained = old_plan()[0]
    timings = {}
    results = {}
    for off in (False, True):
        batch = []
        for name, group in suites(tag, data, off):
            h = execute30(f, group[0])["memory"]
            for r in group[1:]:
                batch.append((r, h, group[0][4]))

        def run(mode):
            if mode == "learned":
                return [actual(f, r, h, judges, trained) for r, h, d in batch]
            if mode == "verify":
                return [(2, roll(f, r, h, ["", 2, 2])["loss"]) for r, h, d in batch]
            return [(-1, solve(mode, r[3], r[5], off, r[4])[0]) for r, h, d in batch]

        def restart(mode):
            # Give the erased history budget to the current objective instead.
            return [solve(mode, r[3], r[5], off, d)[0] for r, h, d in batch]

        modes = ["learned", "original", "near", "verify"]
        records = {k: run(k) for k in modes}
        times = defaultdict(list)
        for i in range(len(modes)):
            for mode in modes[i:] + modes[:i]:
                startwall = perf_counter_ns()
                cpu = process_time_ns()
                values = run(mode)
                times[mode].append(
                    (perf_counter_ns() - startwall, process_time_ns() - cpu)
                )
                if values != records[mode]:
                    raise ValueError("run drift")
        timings[str(off)] = {
            k: dict(
                n=len(batch),
                median_wall_us=round(median(a for a, b in v) / len(batch) / 1000, 2),
                mean_cpu_us=round(mean(b for a, b in v) / len(batch) / 1000, 2),
            )
            for k, v in times.items()
        }
        for i, (name, world, move, delta) in enumerate(receipts[str(off)]["deltas"]):
            a, v = records["learned"][i]
            if a != move or any(diff(v, records[k][i][1]) != delta[k] for k in modes):
                raise ValueError("mismatched receipt")
        row = {}
        for mode in ("near", "original", "equal", "unconditional"):
            refs = records.get(mode) or run(mode)
            both = [min(y, z) for (_, y), z in zip(refs, restart(mode))]
            ours = [y for a, y in records["learned"]]
            row[mode] = {
                key: compare(ours[s], both[s])
                for key, s in [
                    ("all", slice(None)),
                    ("stable", slice(0, None, 2)),
                    ("shifted", slice(1, None, 2)),
                ]
            }
        results[str(off)] = row
        print(tag, off, row, timings[str(off)], flush=True)
    return results, timings


if __name__ == "__main__":
    tag = sys.argv[1]
    results, timings = audit(tag, Path(sys.argv[2]))
    put(ROOT31.parent / ("opportunity31_" + tag + ".json"), results)
    if len(sys.argv) > 3:
        put(Path(sys.argv[3]), timings)
