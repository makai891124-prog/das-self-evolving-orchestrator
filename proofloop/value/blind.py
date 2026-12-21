"""Blocked transfer. Run isolated policies first, then direct tool and naive controls."""

import json, sys, subprocess
from contextlib import contextmanager, ExitStack
from hashlib import sha256
from pathlib import Path
from .train import HERE, charge, model, run, regret, record
from .corpora import SOURCES, load
from ..probe.arena import scenario, draws

SEEDS = range(915702, 915766)
BASELINES = ("random", "far", "local", "both", "knn")
COMPARISONS = [
    ("off", b, 100) for b in ("before", "masked", "prefix", "reversed", *BASELINES)
]
COMPARISONS += [
    ("low", "off", 100),
    ("high", "off", 500),
    ("high", "fixed", 500),
    ("high", "off", 0),
]
COMPARISONS += [(f"stage{j + 1}", f"stage{j}", 100) for j in range(1, 4)]


def signature():
    files = (
        list(HERE.glob("*.py"))
        + [HERE / "policy.json", HERE / "proposals.json"]
        + [
            HERE.parent / k
            for k in [
                "reobserve/replication.json",
                "probe/arena.py",
                "summit/program.py",
            ]
        ]
    )
    return {
        p.relative_to(HERE.parent).as_posix(): sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in files
    }


@contextmanager
def worker(rule):
    req = dict(mode=rule["mode"], stop=rule["stop"])
    with subprocess.Popen(
        [sys.executable, "-I", "-S", "-B", str(HERE / "worker.py")],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as p:
        p.stdin.write(json.dumps(req) + "\n")
        p.stdin.flush()
        try:
            yield p
        finally:
            p.stdin.close()
            if p.wait(timeout=30) != 0:
                raise RuntimeError("worker failed")


def solve(p, arm, case):
    z, y, ids, orders, n = case
    ids = ids[:]
    for order in orders:
        candidates = [j for j in order if j not in ids][:n]
        visible = ids[:4] if arm == "prefix" else ids
        obs = [0] * len(ids) if arm == "masked" else [y[j] for j in visible]
        data = arm, [z[j] for j in visible], obs, [z[j] for j in candidates]
        p.stdin.write(json.dumps(data, separators=(",", ":")) + "\n")
        p.stdin.flush()
        index = int(p.stdout.readline())
        if index == -1 and arm == "priced":
            break
        if not 0 <= index < n:
            raise ValueError("invalid action")
        ids.append(candidates[index])
    return ids


def item(y, ids):
    return [regret(y, ids), len(ids), sha256(str(ids).encode()).hexdigest()[:24]]


def experiment(data, spec):
    X, y = data
    z = scenario(data, 0, 18, 8)[0].tolist()
    rows = []
    with ExitStack() as stack:
        stages = [stack.enter_context(worker(s)) for s in spec["rounds"]]
        latest = stages[-1]
        expensive = stack.enter_context(worker(spec["high_fee"]))
        for seed in SEEDS:
            _, target, start, orders, n = scenario(
                (X, y * (-1 if seed % 2 else 1)), seed, 18, 8
            )
            case = z, target.tolist(), start, orders, n
            picks = {
                k: solve(latest, k, case)
                for k in ["off", "before", "prefix", "masked", "reversed"]
            }
            for i, p in enumerate(stages):
                picks["stage" + str(i + 1)] = solve(p, "priced", case)
            picks["high"] = solve(expensive, "priced", case)
            picks["fixed"] = picks["off"][: spec["high_fee"]["fixed"]]
            picks["low"] = picks["stage4"]
            if any(picks["off"][: len(picks[k])] != picks[k] for k in ["high", "low"]):
                raise ValueError("stopping changed previous actions")
            rows.append({k: item(case[1], ids) for k, ids in picks.items()})
    # Only the benchmark harness knows y. No library result is sent to a worker.
    for seed, row in zip(SEEDS, rows, strict=True):
        case = scenario((X, y * (-1 if seed % 2 else 1)), seed, 18, 8)
        for b in BASELINES:
            score, ids, _ = draws(case, b)
            row[b] = item(case[1].tolist(), ids)
            if score != row[b][0]:
                raise ValueError("scorer mismatch")
        if row["masked"] != row["random"]:
            raise ValueError("negative control")
    return rows


def delta(rows, a, b, fee, price):
    diff = [r[b][0] - r[a][0] for r in rows]
    count = [r[a][1] - r[b][1] for r in rows]
    net = [v - fee * n for v, n in zip(diff, count)]
    ledger = charge(
        price,
        [d + fee * max(-n, 0) for d, n in zip(diff, count)],
        [fee * max(n, 0) for n in count],
    )
    if ledger != sum(net):
        raise ValueError("unbalanced")
    return dict(
        changed=sum(r[a][2] != r[b][2] for r in rows),
        wins=sum(t > 0 for t in net),
        losses=sum(t < 0 for t in net),
        ties=net.count(0),
        gross=sum(diff),
        extra=sum(count),
        net=ledger,
    )


def results(batches, spec):
    price = model(spec["selected"]["price"])
    worth = model(spec["selected"]["worth"])
    flat = [r for rows in batches.values() for r in rows]

    def total(rows):
        return {k: [sum(r[k][j] for r in rows) for j in (0, 1)] for k in rows[0]}

    verdict = {}
    for a, b, fee in COMPARISONS:
        parts = {k: delta(rows, a, b, fee, price) for k, rows in batches.items()}
        all_rows = delta(flat, a, b, fee, price)
        # Domain is the replication unit. Net gains already include each paid call.
        net = [v["net"] for v in parts.values()]
        verdict[f"{a}-{b}@{fee}"] = dict(
            **all_rows, domains=net, accepted=run(worth, net, [0] * len(net))
        )
    return dict(
        episodes=len(flat),
        order=list(batches),
        totals=total(flat),
        per_domain={k: total(v) for k, v in batches.items()},
        contrasts=verdict,
    )


def test(folder):
    lock = json.loads((HERE / "freeze.json").read_bytes())
    if signature() != lock:
        raise ValueError("source or policy changed")
    receipt = HERE / "transfer.json"
    pins = json.loads(receipt.read_bytes())["pins"] if receipt.exists() else {}
    spec = json.loads((HERE / "policy.json").read_bytes())
    batches = {}
    raw = {}
    folder.mkdir(parents=True, exist_ok=True)
    for key in SOURCES:
        data, raw[key] = load(key, folder, pins.get(key))
        batches[key] = experiment(data, spec)
        print(key, len(batches[key]), flush=True)
    blob = json.dumps(batches, sort_keys=True, separators=(",", ":")).encode()
    (folder / "trajectories.json").write_bytes(blob)
    report = results(batches, spec)
    record("transfer", dict(pins=raw, traces=sha256(blob).hexdigest(), **report))


if __name__ == "__main__":
    if sys.argv[1] == "--freeze":
        record("freeze", signature())
    else:
        test(Path(sys.argv[1]))
