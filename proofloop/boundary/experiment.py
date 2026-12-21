"""Select on the prefix. Compare against matched continuations and a tool-frequency placebo."""

import sys, json, subprocess
from contextlib import contextmanager
from pathlib import Path
from random import Random
from hashlib import sha256
from .external import SMALL, LARGE, acquire
from .signals import route, apply, allocate
from .ledger import HERE, OLD, read, put
from .recover import scenario, draws, advance, curve, worker
from .archive import POWERS
from ..observe.trial import lock as original_lock


def lock():
    if original_lock() != read(OLD / "lock.json"):
        raise ValueError("upstream drift")
    files = (
        list(HERE.glob("*.py"))
        + [
            HERE / (k + ".json")
            for k in ["proposals", "corrections", "trained", "ledger", "restored"]
        ]
        + [OLD / f for f in ["r.json", "p.json", "gate.json", "lock.json"]]
    )
    return {
        p.relative_to(HERE.parent).as_posix(): sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in files
    }


@contextmanager
def isolated(sources):
    with subprocess.Popen(
        [sys.executable, "-I", "-S", "-B", str(HERE / "worker.py")],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as p:
        p.stdin.write(json.dumps(sources) + "\n")

        def send(mode, x, y, q):
            p.stdin.write(json.dumps([mode, x, y, q], separators=(",", ":")) + "\n")
            p.stdin.flush()
            return json.loads(p.stdout.readline())

        try:
            yield send
        finally:
            p.stdin.close()
            if p.wait(timeout=30) != 0:
                raise RuntimeError("isolated worker failed")


def queries(z, y, ids):
    return [z[j] for j in ids], [y[j] for j in ids]


def fix(send, case, prefix):
    z, y, _, orders, n = case
    branches = {p: prefix[:] for p in POWERS}
    for order in orders[8:]:
        memo = {}
        for j, power in enumerate(POWERS):
            path = branches[power]
            pool = [i for i in order if i not in path][:n]
            if tuple(path) not in memo:
                memo[tuple(path)] = send(
                    POWERS, *queries(z, y, path), [z[i] for i in pool]
                )
            choice = memo[tuple(path)][j]
            if type(choice) != int or not 0 <= choice < n:
                raise ValueError("candidate index")
            path.append(pool[choice])
    return {"field" + str(k): v for k, v in branches.items()}


def plan(stages, features):
    plans = []
    for j, z in enumerate(features):
        row = {}
        for i, s in enumerate(stages):
            row["s" + str(i + 1)] = route(s, z, True)
            row["w" + str(i + 1)] = route(s, z, False)
        row["on"] = row["s4"]
        row["off"] = row["w4"]
        if row["off"] in ["both", "knn"]:
            raise ValueError("tool present after withdrawal")
        row["uncorrected"] = "both" if row["on"].startswith("field") else row["on"]
        plans.append(row)
    for start in range(0, len(features), 2):
        for k, b in enumerate(allocate(stages[-1], *features[start : start + 2])):
            plans[start + k]["visits"] = b
        first = (
            0
            if features[start]["average"] // 12 <= features[start + 1]["average"] // 12
            else 1
        )
        for j in [0, 1]:
            plans[start + j]["prior_visits"] = 18 if j == first else 12
    return plans


def outcomes(paths, y, prefix):
    values = {}
    for k, p in paths.items():
        if p[:12] != prefix or len(set(p)) != 18 or len(p) != 18:
            raise ValueError("prefix mismatch")
        values[k] = curve(y, p)
    return values


def block(data, amount, seed, spec):
    X, y = data
    Z = scenario(data, 0, 18, 8)[0]
    z = Z.tolist()
    batch = []
    with isolated(spec["experiment"]["sources"]) as send, worker() as (original, _):
        for side in [1, -1]:
            target = y * side
            values = target.tolist()
            prefixes = []
            features = []
            for i in range(amount // 2):
                r = Random(139981 + seed + i)
                ids = r.sample(range(len(z)), 4)
                orders = [r.sample(range(len(z)), 26) for _ in range(14)]
                case = z, values, ids, orders, 8
                prefix = advance(original, case, "final", ids, 12)
                features.append(send("observe", *queries(z, values, prefix), []))
                prefixes.append((case, prefix))
            # Commit the whole schedule for this block before opening even one suffix.
            decisions = plan(spec["stages"], features)
            for i, (case, prefix) in enumerate(prefixes):
                paths = fix(send, case, prefix)
                paths["own"] = advance(original, case, "final", prefix, 18)
                batch.append((side, prefix, case[3], decisions[i], features[i], paths))
    # Separate scoring harness. External outputs never enter either worker.
    result = []
    for side, prefix, orders, dec, zobs, paths in batch:
        target = y * side
        for arm in ["knn", "both", "random"]:
            _, p, _ = draws((Z, target, prefix, orders[8:], 8), arm)
            paths[arm] = p
        row = outcomes(paths, target.tolist(), prefix)
        result.append(
            dict(
                choices=dec,
                observed=zobs,
                curves=row,
                paths=sha256(str(sorted(paths.items())).encode()).hexdigest(),
            )
        )
    return result


def run(cache, tag):
    if read(HERE / "lock.json") != lock():
        raise ValueError("experiment changed")
    spec = read(HERE / "trained.json")
    tables, seed = {"small": (SMALL, 2716401), "large": (LARGE, 3912701)}[tag]
    path = HERE / (tag + ".json")
    pins = read(path)["pins"] if path.exists() else {}
    cache.mkdir(exist_ok=True, parents=True)
    batches = {}
    digests = {}
    sizes = {}
    for key in tables:
        data, digests[key] = acquire(key, cache, pins.get(key))
        sizes[key] = list(data[0].shape)
        batches[key] = block(data, 64, seed, spec)
        print(key, len(batches[key]), flush=True)
    blob = json.dumps(batches, sort_keys=True, separators=(",", ":")).encode()
    (cache / (tag + "-data.json")).write_bytes(blob)
    from .assess import metrics

    put(
        path,
        dict(
            pins=digests,
            sizes=sizes,
            trace=sha256(blob).hexdigest(),
            **metrics(batches),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "--freeze":
        put(HERE / "lock.json", lock())
    else:
        run(Path(sys.argv[2]), sys.argv[1])
