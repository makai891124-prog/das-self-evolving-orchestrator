"""Post-freeze diagnostic. Include a cold policy cache and charge proof startup separately."""

from .refine.blind import *
from .renew_paths import e
from .refine.logic import predicate, world
from time import perf_counter_ns


def replay(cache, tag):
    doc = read(HERE / (tag + ".json"))
    groups = [{}, {}]
    for k, info in doc["sources"].items():
        rows = read(cache / (k + ".json"))["rows"]
        local = [[a, b, {j: w[j] for j in e.LOCAL}] for a, b, w in rows]
        for g, part, z in zip(groups, (rows, local), ("trace", "isolated")):
            if e.hash_of(part) != info[z]:
                raise ValueError("bad rows")
            g[k] = dict(rows=part, telemetry=doc["telemetry"][k])
    return groups


def diagnostics(cache):
    report = {}
    build = []
    for _ in range(5):
        for f in (fun, world, predicate, revised):
            f.cache_clear()
        start = perf_counter_ns()
        revised()
        build.append(perf_counter_ns() - start)
    initialize()
    print("load", build, flush=True)
    for tag in NEW:
        groups = replay(cache, tag)
        items = checked(groups)
        raw = list(raw_paths(groups))
        for kind, part_ in [("interrupted", items), ("pilot", raw)]:
            ref = cost("walk", part_)
            modes = ["walk", "+", "Y", "X", "tree"]
            times = {m: [] for m in modes}
            for j in range(5):
                for mode in modes[j:] + modes[:j]:
                    clear()
                    start = perf_counter_ns()
                    result = cost(mode, part_)
                    times[mode].append(perf_counter_ns() - start)
                    if result != ref:
                        raise ValueError("ledger")
            report[tag + "-" + kind] = times
            print(
                tag,
                kind,
                {k: round(median(v) / 1e6, 2) for k, v in times.items()},
                flush=True,
            )
    # Store measurements outside the immutable research package.
    with (cache.parent / "cold.json").open("w", encoding="utf8") as f:
        json.dump(dict(proof_start=build, batches=report), f)


if __name__ == "__main__":
    diagnostics(Path(sys.argv[1]))
