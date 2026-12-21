"""Frozen two-task blocks. Separate prospective budgets from later shadow continuations."""

import json, sys, subprocess
from contextlib import contextmanager
from pathlib import Path
from hashlib import sha256
from .journal import HERE, read, put
from .tables import R, P, load
from .fit import program, reg
from .gate import guard
from ..summit.program import parse
from ..probe.arena import scenario, draws

CONTRASTS = [
    ("final", b)
    for b in ("random", "knn", "both", "previous", "null", "blind", "prefix", "far")
] + [
    ("s2", "s1"),
    ("s3", "s2"),
    ("final", "s3"),
    ("learned", "swap"),
    ("learned", "final"),
    ("learned", "on_knn"),
    ("learned", "on_both"),
    ("learned", "timed_knn"),
    ("learned", "timed_both"),
]


def lock():
    files = list(HERE.glob("*.py")) + [
        HERE / (k + ".json")
        for k in ["programs", "repair", "failures", "trained", "gate"]
    ]
    files += [
        HERE.parent / k
        for k in [
            "value/worker.py",
            "value/core.py",
            "summit/program.py",
            "probe/arena.py",
            "value/review.json",
            "value/transfer.json",
            "value/confirmation.json",
        ]
    ]
    return {
        p.relative_to(HERE.parent).as_posix(): sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in files
    }


@contextmanager
def worker():
    policy = read(HERE / "trained.json")
    spec = dict(
        models=[k["trees"] for k in policy["stages"]],
        bid=program(policy["budget"]["bid"]),
        null=program(policy["selected"]["falsify"]),
    )
    with subprocess.Popen(
        [sys.executable, "-I", "-S", "-B", str(HERE / "worker.py")],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as proc:

        def send(payload):
            proc.stdin.write(json.dumps(payload, separators=(",", ":")) + "\n")
            proc.stdin.flush()
            return int(proc.stdout.readline())

        proc.stdin.write(json.dumps(spec) + "\n")
        proc.stdin.flush()
        try:
            yield send, policy["budget"]["sign"]
        finally:
            proc.stdin.close()
            if proc.wait(timeout=45) != 0:
                raise ValueError("inference failure")


def advance(send, case, mode, ids, end):
    z, y, _, orders, n = case
    ids = ids[:]
    while len(ids) < end:
        pool = [i for i in orders[len(ids) - 4] if i not in ids][:n]
        visible = ids[:4] if mode == "prefix" else ids
        paid = [y[i] for i in visible] if mode != "blind" else [0] * len(ids)
        j = send([mode, [z[i] for i in visible], paid, [z[i] for i in pool]])
        if not 0 <= j < n:
            raise ValueError("action")
        ids.append(pool[j])
    return ids


def sample(y, ids):
    return [reg(y, ids), len(ids), sha256(str(ids).encode()).hexdigest()[:20]]


def pair(send, sign, cases):
    starts = []
    scores = []
    for case in cases:
        ids = advance(send, case, "final", case[2], 12)
        starts.append(ids)
        scores.append(send(["bid", [], [case[1][j] for j in ids], []]))
    win = 0 if sign * scores[0] >= sign * scores[1] else 1
    budgets = [18 if k == win else 12 for k in range(2)]
    active = [
        advance(send, c, "final", ids, b) for c, ids, b in zip(cases, starts, budgets)
    ]
    # The realized allocations have been spent. Only now open counterfactual continuations.
    results = []
    for case, ids, b in zip(cases, active, budgets):
        path = advance(send, case, "final", ids, 18)
        other = 30 - b
        row = dict(learned=ids, swap=path[:other], final=path[:15])
        for k, name in [
            (0, "s1"),
            (1, "s2"),
            (2, "s3"),
            ("previous", "previous"),
            ("blind", "blind"),
            ("null", "null"),
            ("prefix", "prefix"),
        ]:
            row[name] = advance(send, case, k, case[2], 15)
        results.append(row)
    return results, scores


def panel(data, amount, seed):
    z0 = scenario(data, 0, 18, 8)[0].tolist()
    X, y = data
    histories = []
    ties = 0
    with worker() as (send, sign):
        for b in [1, -1]:
            target = y * b
            yt = target.tolist()
            for i in range(0, amount // 2, 2):
                cases = []
                for seed_i in [seed + i, seed + i + 1]:
                    _, _, ids, orders, n = scenario((X, target), seed_i, 18, 8)
                    cases.append((z0, yt, ids, orders, n))
                picks, score = pair(send, sign, cases)
                ties += int(score[0] == score[1])
                histories.extend((b, c[2], c[3], r) for c, r in zip(cases, picks))
    # Tool baselines run only after all isolated actions on the table are complete.
    Z = scenario(data, 0, 18, 8)[0]
    rows = []
    for b, start, orders, row in histories:
        target = y * b
        n = len(row["learned"])
        for k in ["random", "knn", "both", "far"]:
            _, full, _ = draws((Z, target, start, orders, 8), k)
            row[k] = full[:15]
            if k in ("knn", "both"):
                row["timed_" + k] = full[:n]
                prefix = row["learned"][:12]
                _, enabled, _ = draws((Z, target, prefix, orders[8 : n - 4], 8), k)
                row["on_" + k] = enabled
        for k, ids in row.items():
            if len(set(ids)) != len(ids) or ids[:4] != start:
                raise ValueError("invalid path")
        if any(
            len(row["learned"]) != len(row[k]) or row[k][:12] != row["learned"][:12]
            for k in ["on_both", "on_knn"]
        ):
            raise ValueError("mismatched tool toggle")
        rows.append({k: sample(target.tolist(), ids) for k, ids in row.items()})
    for j in range(0, len(rows), 2):
        if any(rows[j][k][1] + rows[j + 1][k][1] != 30 for k in rows[j]):
            raise ValueError("budget leak")
    return rows, ties


def summarize(batches):
    gate = parse(read(HERE / "gate.json")["text"], "judge")
    grouped = {}
    for name, rows in batches.items():
        grouped[name] = {
            k: [sum(r[k][j] for r in rows) for j in [0, 1]] for k in rows[0]
        }
    totals = {
        k: [sum(z[k][i] for z in grouped.values()) for i in (0, 1)]
        for k in next(iter(grouped.values()))
    }
    contrasts = {}
    for left, right in CONTRASTS:
        a, b, c, d = [
            [z[k][i] for z in grouped.values()]
            for k, i in [(left, 0), (right, 0), (left, 1), (right, 1)]
        ]
        if c != d:
            raise ValueError("unbalanced comparison")
        blocks = []
        directions = [0, 0]
        for name, rows in batches.items():
            for i in range(0, len(rows), 2):
                v = sum(r[right][0] - r[left][0] for r in rows[i : i + 2])
                blocks.append(v)
                directions[int(i >= len(rows) // 2)] += v
        delta = [q - p for p, q in zip(a, b)]
        if sum(delta) != sum(blocks):
            raise ValueError("ledger error")
        contrasts[left + "-" + right] = dict(
            net=sum(delta),
            domains=delta,
            by_direction=directions,
            accepted=guard(gate, a, b, c, d),
            blocks=[
                sum(v > 0 for v in blocks),
                blocks.count(0),
                sum(v < 0 for v in blocks),
            ],
        )
    return dict(
        totals=totals, order=list(batches), domains=grouped, contrasts=contrasts
    )


def trial(folder, key):
    if lock() != read(HERE / "lock.json"):
        raise ValueError("unfrozen")
    folder.mkdir(parents=True, exist_ok=True)
    tables, n, seed = {"r": (R, 48, 6148920), "p": (P, 64, 1806100)}[key]
    dest = HERE / (key + ".json")
    pins = read(dest)["pins"] if dest.exists() else {}
    batches = {}
    digests = {}
    ties = {}
    for name in tables:
        data, digests[name] = load(name, folder, pins.get(name))
        batches[name], ties[name] = panel(data, n, seed)
        print(name, len(batches[name]), flush=True)
    blob = json.dumps(batches, sort_keys=True, separators=(",", ":")).encode()
    (folder / (key + "-episodes.json")).write_bytes(blob)
    put(
        dest,
        dict(
            pins=digests,
            trace=sha256(blob).hexdigest(),
            ties=ties,
            **summarize(batches),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "--freeze":
        put(HERE / "lock.json", lock())
    else:
        trial(Path(sys.argv[2]), sys.argv[1])
