"""Instrument replay. Timing samples are observations, never bitwise CI targets."""

from pathlib import Path
from hashlib import sha256
import json, sys, time, statistics, ctypes
from random import Random
from unittest.mock import patch
from ..eligibility_confirm import COLUMNS, acquire
from ..eligibility.blind import external, tables, R, P, PAST
from ..eligibility.propose import HERE as OLD, read, put
from ..boundary.experiment import queries, plan
from ..boundary.signals import compile_signals, field, field_choice, observe
from ..observe.trial import advance, scenario
from ..observe.features import decide, normalize
from ..summit.program import parse

HERE = Path(__file__).resolve().parent
LOCAL = ("field0", "field4", "field10", "own")
ARMS = LOCAL + ("random", "both", "knn")


def stamp():
    if sys.platform == "win32":
        kernel = ctypes.windll.kernel32
        counter = ctypes.c_ulonglong()
        if not kernel.QueryThreadCycleTime(ctypes.c_void_p(-2), ctypes.byref(counter)):
            raise OSError("thread meter failed")
        return counter.value
    return time.thread_time_ns()


def hash_of(rows):
    return sha256(
        json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def foreign(z, paid, q, k):
    import numpy as np

    pts, vals, pool = np.asarray(z), np.asarray(paid), np.asarray(q)
    y = np.rint(
        1000 * (vals - vals.min()) / max(1e-12, vals.max() - vals.min())
    ).astype(int)
    if k == "knn":
        from sklearn.neighbors import KNeighborsRegressor

        score = (
            -KNeighborsRegressor(n_neighbors=3, weights="distance", algorithm="kd_tree")
            .fit(pts, y)
            .predict(pool)
        )
    else:
        dist = np.rint(
            np.sqrt(np.mean((pool[:, None, :] - pts[None, :, :]) ** 2, axis=2))
        ).astype(int)
        w = 1 / (0.03 + (dist / 500.0) ** 2)
        score = (
            w @ np.exp(-8 * np.array(y) / 1000) / w.sum(axis=1)
            + 0.7 * dist.min(axis=1) / 500.0
        )
    return int(np.argmax(score))


def engine():
    spec = read(PAST / "trained.json")
    functions = compile_signals(spec["experiment"]["sources"])
    model = read(PAST.parent / "observe/trained.json")["stages"][-1]["trees"]

    def pick(k, x, paid, q):
        if k == "own":
            return decide(
                model,
                [[a // 10 for a in v] for v in x],
                normalize(paid),
                [[a // 10 for a in v] for v in q],
            )
        if k == "random":
            return 0
        if k.startswith("field"):
            return field_choice(field(x, paid, q, functions), int(k[5:]))
        return foreign(x, paid, q, k)

    return spec, functions, pick


def replay(data, seed, expected=None, local_only=False):
    X, y = data
    z = scenario(data, 0, 18, 8)[0].tolist()
    spec, functions, pick = engine()
    metrics = {
        k: [] for k in (("prefix", "features") + (LOCAL if local_only else ARMS))
    }
    rows = []
    start_cpu = time.process_time_ns()
    start_wall = time.perf_counter_ns()
    for side in (1, -1):
        vals = (y * side).tolist()
        bottom = min(vals)
        span = max(vals) - bottom
        hist = []
        for i in range(32):
            rng = Random(139981 + seed + i)
            start = rng.sample(range(len(z)), 4)
            orders = [rng.sample(range(len(z)), 26) for _ in range(14)]

            def draw(arg):
                _, x, v, q = arg
                return pick("own", x, v, q)

            ts = stamp()
            prefix = advance(draw, (z, vals, start, orders, 8), "final", start, 12)
            metrics["prefix"].append(stamp() - ts)
            ts = stamp()
            signal = observe(functions, *queries(z, vals, prefix))
            metrics["features"].append(stamp() - ts)
            hist.append((prefix, orders, signal))
        decisions = plan(spec["stages"], [r[2] for r in hist])
        for i, (prefix, orders, _) in enumerate(hist):
            dec = decisions[i]
            paths = {}
            values = {}
            pre = min(vals[j] for j in prefix)
            width = max(vals[j] for j in prefix) - pre
            for k in LOCAL if local_only else ARMS:
                ids = prefix[:]
                best = pre
                curve = [best]
                for order in orders[8:]:
                    pool = [j for j in order if j not in ids][:8]
                    args = (*queries(z, vals, ids), [z[j] for j in pool])
                    ts = stamp()
                    chosen = pick(k, *args)
                    metrics[k].append(stamp() - ts)
                    if not 0 <= chosen < len(pool):
                        raise ValueError("invalid choice")
                    ids.append(pool[chosen])
                    best = min(best, vals[ids[-1]])
                    curve.append(best)
                paths[k] = ids
                # Evaluation regret and paid-only progress are separate channels.
                reg = [round(100000 * (v - bottom) / span) for v in curve]
                change = [
                    min(1000000, round(1000 * (pre - v) / max(1e-12, width)))
                    for v in curve
                ]
                values[k] = [reg, change]
            trace = sha256(str(sorted(paths.items())).encode()).hexdigest()
            if expected is not None:
                r = expected[len(rows)]
                if (
                    trace != r["paths"]
                    or dec != r["choices"]
                    or any(v[0][::3] != r["curves"][k] for k, v in values.items())
                ):
                    raise ValueError(
                        "mismatch "
                        + str(len(rows))
                        + " "
                        + str((trace == r["paths"], dec == r["choices"]))
                    )
            rows.append([dec["on"], dec["off"], values])
    return rows, dict(
        cpu_ns=time.process_time_ns() - start_cpu,
        wall_ns=time.perf_counter_ns() - start_wall,
        unit="thread_cycles" if sys.platform == "win32" else "thread_ns",
        actions={
            k: [len(v), sum(v), int(statistics.median(v))] for k, v in metrics.items()
        },
    )


def history(cache, dest):
    import sklearn.neighbors

    dest.mkdir(parents=True, exist_ok=True)
    with patch.dict(external.SMALL, R), patch.dict(tables.P, P):
        for tag, filename, source, fetch, seed in [
            ("r", "r", R, external.acquire, 18017001),
            ("p", "p", P, tables.load, 18203003),
            ("final", "third", COLUMNS, acquire, 18819200),
        ]:
            doc = read(OLD / (tag + ".json"))
            archive = cache / (filename + "-data.json")
            if sha256(archive.read_bytes()).hexdigest() != doc["digest"]:
                raise ValueError("damaged history")
            expected = read(archive)
            for j, name in enumerate(source):
                target = dest / (name + ".json")
                if target.exists():
                    continue
                data, _ = (
                    fetch(cache, name, doc["pins"][name])
                    if fetch is acquire
                    else fetch(name, cache, doc["pins"][name])
                )
                rows, m = replay(data, seed + j * 100, expected[name])
                put(target, dict(rows=rows, telemetry=m, hash=hash_of(rows)))
                print(name, m["cpu_ns"] // 1000000, m["actions"]["knn"][-1], flush=True)


if __name__ == "__main__":
    history(Path(sys.argv[1]), Path(sys.argv[2]))
