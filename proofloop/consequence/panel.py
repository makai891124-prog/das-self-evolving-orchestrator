"""A common observation budget: split six continuation queries without seeing their labels."""

from .lab import *
import ast
from .repair import repair, sensory


def programs():
    d = read(HERE / "checks.json")
    experiments = {}
    controls = {"hold": "hold"}
    for i, (s, r) in enumerate(d["trial"]):
        if "error" not in r and s not in experiments.values():
            experiments[str(i)] = s
    for i, (s, r) in enumerate(d["adjust"]):
        if (
            "error" not in r
            and r.get("data_changes", 0) > 0
            and s not in controls.values()
        ):
            controls[str(i)] = s
    return experiments, controls


def pairs(rows, job, withdraw):
    return [resolve(r, job, withdraw) for r in rows]


def play(row, pair, k):
    a, b = pair
    if a == b:
        return row[2][a][0][6]
    return min(row[2][a][0][k], row[2][b][0][6 - k])


def paid(rows, ab, k, fees):
    x = []
    y = []
    for i in EARLY:
        a, b = ab[i]
        # Aliased policies share one complete trajectory and send no invented evidence.
        if a == b:
            x.append(0)
            y.append(0)
        else:
            x.append(rows[i][2][a][1][k])
            y.append(rows[i][2][b][1][6 - k])
    return (
        x,
        y,
        k,
        *[max(1, sum(fees[ab[i][j]] for i in EARLY) // 320000) for j in (0, 1)],
    )


def evaluate(rows, ab, indices, k, fees):
    loss = expense = external = 0
    for i in indices:
        a, b = ab[i]
        loss += play(rows[i], (a, b), k)
        expense += k * fees[a] + (6 - k) * fees[b]
        external += int(a not in LOCAL) * k + int(b not in LOCAL) * (6 - k)
    return [loss, expense, external]


def build(records, withdraw, fees, controls):
    blocks = []
    for d in records.values():
        rows = d["rows"]
        jobs_here = []
        for job in jobs():
            ab = pairs(rows, job, withdraw)
            if withdraw and any(k not in LOCAL for p in ab for k in p):
                raise ValueError("tool leak")
            pilot = []
            later = []
            choices = []
            for k in range(7):
                pilot.append(evaluate(rows, ab, EARLY, k, fees))
                later.append(evaluate(rows, ab, LATE, k, fees))
                args = paid(rows, ab, k, fees)
                choices.append({key: after(s, *args) for key, s in controls.items()})
            jobs_here.append([pilot, later, choices])
        blocks.append(jobs_here)
    return blocks


def options(blocks, j, experiments, controls):
    # Only histories preceding the new table are available to the proposal search.
    g = [
        (b[j][0][0][0] + b[j][1][0][0] - b[j][0][6][0] - b[j][1][6][0]) // 64
        for b in blocks
    ]
    costs = [
        sum(b[j][0][k][1] + b[j][1][k][1] for b in blocks)
        // (len(blocks) * 384 * 10000)
        for k in (6, 0)
    ]
    sources = {0: ["endpoint"], 6: ["endpoint"]}
    for i, s in experiments.items():
        for k in trials(s, g, *costs):
            sources.setdefault(k, []).append(i)
    return [
        (k, name, sources[k])
        for k in sorted(sources)
        for name in controls
        if name == "hold" or 0 < k < 6
    ]


def tally(blocks, j, k, ctrl):
    result = [0] * 6
    for b in blocks:
        x, y, d = b[j]
        t = d[k][ctrl]
        for i in range(3):
            result[i] += x[k][i] + y[t][i]
        result[3] += y[t][0]
        result[4] += y[k][0] - y[t][0]
        result[5] += int(k != t)
    return result
