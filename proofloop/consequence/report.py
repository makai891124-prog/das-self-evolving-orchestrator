"""Paired withdrawal and cost comparisons. All policies use the same common prefixes."""

from .economy import *
from random import Random


def restricted(records, telemetry, off, fees, schedule, repairs, allowance):
    # Simulated meter with the observed median for each solver on the test table.
    # A fixed order, independent of the outcomes. After exhaustion a job retains its prefix.
    losses = []
    counts = []
    for i, (name, d) in enumerate(records.items()):
        rows = d["rows"]
        cost = {k: v[2] for k, v in telemetry[name]["actions"].items()}
        remaining = allowance
        loss = used = 0
        order = list(range(len(schedule)))
        Random(199297 + i).shuffle(order)
        for j in order:
            k, ctrl, _ = schedule[j]
            ab = pairs(rows, jobs_cached()[j], off)

            def spend(index, path):
                nonlocal remaining, used
                row = rows[index]
                n = {}
                for action in path:
                    if cost[action] > remaining:
                        break
                    remaining -= cost[action]
                    used += 1
                    n[action] = n.get(action, 0) + 1
                return min(
                    [row[2]["own"][0][0]] + [row[2][a][0][v] for a, v in n.items()]
                ), sum(n.values())

            if ctrl in repairs:
                lead = int(k == 0)
                for a, b in zip(EARLY, LATE):
                    u, v = ab[a][lead], ab[a][1 - lead]
                    early, n = spend(a, [u] * 6)
                    later = lead
                    m = 0
                    if n == 6 and u != v:
                        paid = rows[a][2][u][1][6]
                        m = charge(
                            repairs[ctrl], paid, fees[u] // 10000, fees[v] // 10000
                        )
                        alternative, h = spend(a, [v] * m)
                        early = min(early, alternative)
                        if h and rows[a][2][v][1][h] > paid:
                            later = 1 - lead
                    loss += early + spend(b, [ab[b][later]] * (6 - m))[0]
            else:
                complete = True
                for a in EARLY:
                    u, v = ab[a]
                    w, n = spend(a, [u] * k + [v] * (6 - k))
                    loss += w
                    complete = complete and n == 6
                new = (
                    after(ctrls()[ctrl], *paid_inputs(rows, ab, k, fees))
                    if complete
                    else k
                )
                for a in LATE:
                    u, v = ab[a]
                    loss += spend(a, [u] * new + [v] * (6 - new))[0]
        losses.append(loss)
        counts.append([used, allowance - remaining])
    return dict(loss=sum(losses), domains=losses, usage=counts, limit=allowance)


paid_inputs = paid


@lru_cache(None)
def ctrls():
    return read(HERE / "policy.json")["controls"]


def summary(records, clean, telemetry):
    data = read(HERE / "policy.json")
    reps = data["repairs"]
    report = {}
    for stage in data["stages"]:
        for name, off, bank in [("on", False, records), ("off", True, clean)]:
            fees = stage["fees"]
            state = stage[name]
            blocks = build(bank, off, fees, data["controls"])
            schedules = {"paid": state["selection"]}
            if stage["tables"] == 18:
                schedules.update(
                    unpriced=state["unconstrained"],
                    no_borrow=state["no_repair"],
                    old=old_plan(),
                    trust=[[6, "hold", []]] * 31,
                    reverse=[[0, "hold", []]] * 31,
                    delay=[[3, "hold", []]] * 31,
                )
            for label, schedule in schedules.items():
                per_job = program_run(bank, blocks, off, fees, schedule, reps)
                totals = column_sum(per_job)
                if off and totals[2]:
                    raise ValueError("foreign action")
                limited = (
                    restricted(
                        bank,
                        telemetry,
                        off,
                        fees,
                        schedule,
                        reps,
                        state["limit"] // stage["tables"],
                    )
                    if stage["tables"] == 18
                    else None
                )
                parts = []
                for key, bl in zip(bank, blocks):
                    row = program_run({key: bank[key]}, [bl], off, fees, schedule, reps)
                    parts.append(column_sum(row))
                rec = dict(totals=totals, domains=parts)
                if limited:
                    rec["limited"] = limited
                if label == "paid" and stage["tables"] == 18:
                    rec["jobs"] = per_job
                report[str(stage["tables"]) + "_" + name + "_" + label] = rec
    baseline = {
        k: sum(r[2][k][0][6] for v in records.values() for r in v["rows"]) for k in ARMS
    }
    return dict(
        n=64 * 31 * len(records),
        order=list(records),
        strategies=report,
        controls=baseline,
    )
