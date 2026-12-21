"""Confirmation on PMLB. No changes to the trained policy, worker or fee."""

import gzip, io, json, sys, time
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
from urllib.error import URLError
import numpy as np
from .timing_program import control
from .value.blind import worker, solve, scenario, draws, delta, item, signature
from .value.train import model, run, record, HERE, regret
from .value.core import scale

REV = "7c1f4bdc00136dc2e55c87fa6b8ba6e8af6d1a68"
TABLES = {
    "192_vineyard": 52,
    "197_cpu_act": 8192,
    "210_cloud": 108,
    "218_house_8L": 22784,
    "225_puma8NH": 8192,
    "228_elusage": 55,
    "503_wind": 6574,
    "522_pm10": 500,
}
SEEDS = range(3819020, 3819068)
TESTS = [
    ("high", "placebo", 500),
    ("high", "off", 500),
    ("high", "fixed", 500),
    ("high", "on", 500),
    ("off", "prefix", 100),
    ("off", "before", 100),
    ("off", "knn", 100),
    ("off", "random", 100),
    ("off", "both", 100),
]


def freeze():
    if signature() != json.loads((HERE / "freeze.json").read_bytes()):
        raise ValueError("invalid first-stage lock")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in [
            HERE / "freeze.json",
            HERE / "timing.json",
            HERE / "transfer.json",
            HERE.parent / "timing_program.py",
            Path(__file__),
        ]
    }


def fetch(name, path, pin):
    addr = (
        "https://media.githubusercontent.com/media/EpistasisLab/pmlb/"
        + REV
        + "/datasets/"
        + name
        + "/"
        + name
        + ".tsv.gz"
    )
    f = path / (name + ".tsv.gz")
    if not f.exists():
        for n in range(4):
            try:
                with urlopen(addr, timeout=40) as stream:
                    blob = stream.read(4000001)
                if (
                    len(blob) > 4000000
                    or not blob.startswith(b"\x1f\x8b")
                    or (pin and sha256(blob).hexdigest() != pin)
                ):
                    raise ValueError("payload mismatch")
                with f.open("xb") as fd:
                    fd.write(blob)
                break
            except (URLError, TimeoutError):
                if n == 3:
                    raise
                time.sleep(n + 2)
    digest = sha256(f.read_bytes()).hexdigest()
    if pin and digest != pin:
        raise ValueError("changed PMLB source")
    with gzip.open(f) as z:
        data = z.read(12000001)
    if len(data) > 12000000 or data.splitlines()[0].split(b"\t")[-1] != b"target":
        raise ValueError("schema")
    a = np.loadtxt(io.BytesIO(data), delimiter="\t", skiprows=1)
    if len(a) != TABLES[name] or not np.isfinite(a).all():
        raise ValueError("shape")
    return (a[:, :-1], a[:, -1]), digest


def truncate(rule, fn, y, ids):
    for j in range(rule["start"], len(ids)):
        if run(fn, scale([y[i] for i in ids[:j]])) * rule["direction"] <= rule["cut"]:
            return ids[:j]
    return ids


def panel(data, spec, permutation):
    X, y = data
    policy = spec["high_fee"]
    fn = model(policy["stop"]["key"])
    z = scenario(data, 0, 18, 8)[0].tolist()
    rows = []
    paths = []
    with worker(policy) as w:
        for seed in SEEDS:
            _, target, ids, orders, n = scenario(
                (X, y * (-1 if seed % 2 else 1)), seed, 18, 8
            )
            case = z, target.tolist(), ids, orders, n
            picks = {
                k: solve(w, k, case) for k in ["off", "prefix", "before", "priced"]
            }
            picks["high"] = picks.pop("priced")
            picks["fixed"] = picks["off"][: policy["fixed"]]
            if picks["high"] != truncate(policy["stop"], fn, case[1], picks["off"]):
                raise ValueError("stop disagreement")
            rows.append({k: item(case[1], v) for k, v in picks.items()})
            paths.append((case[1], picks["off"]))
    for seed, row in zip(SEEDS, rows, strict=True):
        case = scenario((X, y * (-1 if seed % 2 else 1)), seed, 18, 8)
        for method in ["knn", "random", "both"]:
            _, path, _ = draws(case, method)
            target = case[1].tolist()
            row[method] = item(target, path)
            if method == "knn":
                row["on"] = item(target, truncate(policy["stop"], fn, target, path))
    # Placebo is scoring only. Retrieving the entire curve is never free to the solver.
    # Each other trial is equally likely under a uniform derangement.
    exact = 0
    for side in (0, 1):
        block = list(range(side, len(rows), 2))
        perm = run(permutation, len(block))
        if sorted(perm) != list(range(len(block))) or any(
            i == p for i, p in enumerate(perm)
        ):
            raise ValueError("invalid placebo")
        for i, t in enumerate(block):
            target, path = paths[t]
            n = rows[block[perm[i]]]["high"][1]
            rows[t]["placebo"] = item(target, path[:n])
            # 23 times the exact expected reduction relative to the randomized schedule.
            curve = {j: regret(target, path[:j]) for j in range(12, 19)}
            exact += sum(
                curve[rows[u]["high"][1]] - rows[t]["high"][0] for u in block if u != t
            )
        if sorted(rows[u]["high"][1] for u in block) != sorted(
            rows[u]["placebo"][1] for u in block
        ):
            raise ValueError("budget mismatch")
    return rows, exact


def confirm(folder):
    if freeze() != json.loads((HERE / "second_freeze.json").read_bytes()):
        raise ValueError("changed sources")
    p = HERE / "confirmation.json"
    pins = json.loads(p.read_bytes())["pins"] if p.exists() else {}
    folder.mkdir(exist_ok=True, parents=True)
    spec = json.loads((HERE / "policy.json").read_bytes())
    price = model(spec["selected"]["price"])
    worth = model(spec["selected"]["worth"])
    batches = {}
    checks = {}
    exact = {}
    j, permutation = control()
    for name in TABLES:
        data, checks[name] = fetch(name, folder, pins.get(name))
        batches[name], exact[name] = panel(data, spec, permutation)
        print(name, len(batches[name]), flush=True)
    blob = json.dumps(batches, sort_keys=True, separators=(",", ":")).encode()
    (folder / "paired.json").write_bytes(blob)
    flat = [row for rows in batches.values() for row in rows]
    totals = {k: [sum(row[k][i] for row in flat) for i in (0, 1)] for k in flat[0]}
    results = {}
    for a, b, fee in TESTS:
        net = [delta(rows, a, b, fee, price)["net"] for rows in batches.values()]
        results[f"{a}-{b}@{fee}"] = dict(
            **delta(flat, a, b, fee, price),
            domains=net,
            accepted=run(worth, net, [0] * len(net)),
        )
    record(
        "confirmation",
        dict(
            control=j,
            pins=checks,
            order=list(TABLES),
            episodes=len(flat),
            traces=sha256(blob).hexdigest(),
            totals=totals,
            contrasts=results,
            exact_numerators=exact,
            denominator=len(SEEDS) // 2 - 1,
            exact_accepted=run(worth, list(exact.values()), [0] * len(exact)),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "--freeze":
        record("second_freeze", freeze())
    else:
        confirm(Path(sys.argv[1]))
