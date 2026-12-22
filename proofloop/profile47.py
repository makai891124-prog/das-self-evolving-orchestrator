"""Warm local timings on archived reserve46 only. Prints one JSON object."""

import json
import os
import platform
import statistics
import sys
import time
from importlib.metadata import version

from threadpoolctl import threadpool_info

from .query47 import policy as p


def examples(model):
    # First eligible main prefix for each gate outcome, original encoding only.
    panels = {"open": [], "closed": []}
    labels = []
    f = p.v.policies()[0]
    for tag in p.B.TAGS:
        seen = set()
        for batch in range(2):
            doc = p.read(p.B.Q / f"{tag}{batch}.json")
            for key in sorted(doc):
                _, off, flip = map(int, key.split("_"))
                if flip:
                    continue
                for idx, row in enumerate(doc[key]):
                    x = row["main"]["root"]
                    if not x:
                        continue
                    gate = "open" if p.query(model, x) else "closed"
                    if gate in seen:
                        continue
                    i, j = divmod(idx, 4)
                    tasks = p.reserve46.fresh(tag, batch, bool(off), False)
                    _, task, seed = next(z for z in tasks if z[0] == i)
                    prior = p.v.play(f, task(0, 0), None, 0, False)[0]
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    base = p.v.base(f, prior, trip, p.v.fixed())[1]
                    p.v.query_meter(trip[0], len(base))
                    tape = p.v.Tape(trip[0], base, seed + 800 + j)
                    state = p.start(tape, 0)
                    assert state[-1] == x and len(state[0]) == 49
                    panels[gate].append((tape, state[0]))
                    labels.append([tag, key, i, j, gate, len(base)])
                    seen.add(gate)
        assert seen == set(panels)
    return panels, labels


def batch_time(panel, model, reference=None):
    for tape, _ in panel:
        tape.memo.clear()
    # Each deploy resets its own native meter. Time entire domain blocks because
    # GetProcessTimes can charge CPU in coarse ticks even with a fine return type.
    cpu = time.process_time_ns()
    wall = time.perf_counter_ns()
    if model is None:
        paths = [p.last.prior.original(t, 0)[0] for t, _ in panel]
    else:
        paths = [p.deploy(t, 0, model)[1] for t, _ in panel]
    wall = time.perf_counter_ns() - wall
    cpu = time.process_time_ns() - cpu
    calls = 0
    for (tape, prefix), path in zip(panel, paths, strict=True):
        assert tuple(path[:49]) == prefix
        assert len(path) == len(set(x for y, x in path)) == 54
        n = 54 - len(tape.start)
        p.v.query_meter(tape.row, n)
        calls += n
    if reference is not None:
        assert paths == reference
    return [wall, cpu, calls], paths


def summarize(blocks, rows):
    def ms(values):
        return round(statistics.mean(values) / (rows * 1e6), 4)

    wall, cpu, calls = zip(*blocks)
    assert len(set(calls)) == 1
    return dict(
        runs=rows * len(blocks),
        measured_calls=sum(calls),
        wall_ms_per_case=ms(wall),
        median_block_wall_ms_per_case=ms([statistics.median(wall)]),
        cpu_ms_per_case=ms(cpu),
    )


def run():
    model = p.read(p.HERE / "updates.json")[-1]["model"]
    assert model["constant"] == 0
    variants = dict(
        real=model,
        withdraw=dict(model, gate=[0]),
        blind=dict(model, route=[0]),
        v43=None,
    )
    panels, labels = examples(model)
    baselines = {}
    raw = {}
    for gate, panel in panels.items():
        raw[gate] = {}
        for k, config in variants.items():
            _, baselines[gate, k] = batch_time(panel, config)
            raw[gate][k] = []
    orders = []
    # A balanced four-method crossover, then reverse the schedule.
    for r in range(8):
        rotation = min(r, 7 - r)
        order = [list(variants)[(rotation + i) % 4] for i in (0, 1, 3, 2)]
        gates = list(panels)[:: (1 if r % 2 else -1)]
        orders.append([gates, order])
        for gate in gates:
            for k in order:
                times, _ = batch_time(panels[gate], variants[k], baselines[gate, k])
                raw[gate][k].append(times)
    raw["all"] = {
        k: [
            [sum(z) for z in zip(a, b, strict=True)]
            for a, b in zip(raw["open"][k], raw["closed"][k], strict=True)
        ]
        for k in variants
    }
    stats = {}
    for gate, record in raw.items():
        rows = len(labels) if gate == "all" else len(panels[gate])
        stats[gate] = {k: summarize(v, rows) for k, v in record.items()}
        assert len({v["measured_calls"] for v in stats[gate].values()}) == 1
    return dict(
        environment=dict(
            os=platform.platform(),
            cpu=platform.processor(),
            cpus=os.cpu_count(),
            python=sys.version.split()[0],
            versions={
                k: version(k) for k in ("numpy", "ioh", "scikit-learn", "networkx")
            },
            pools=[[v["internal_api"], v["num_threads"]] for v in threadpool_info()],
            clocks={
                k: time.get_clock_info(k).implementation
                for k in ("process_time", "perf_counter")
            },
        ),
        limits=[
            "Archived reserve46, main, unmirrored, one eligible case per domain per gate side.",
            "Warm process, one untimed pass per case and method. No machine isolation.",
            "Timed from an existing Tape through step 54, including native calls and deployment checks.",
            "Excludes tape construction, prior, initial prefix, training, offline audit and extra checks.",
            "Blind retains acquisition and feature computation. CPU may be quantized by the OS.",
            "Balanced sample and repeated cases do not estimate population speed or transfer.",
        ],
        labels_tag_key_i_j_gate_prefix=labels,
        model=model,
        rounds=len(orders),
        same_prefix_steps=49,
        orders=orders,
        stats=stats,
        raw_block_wall_ns_cpu_ns_calls=raw,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(json.dumps(run(), sort_keys=True, separators=(",", ":")))
