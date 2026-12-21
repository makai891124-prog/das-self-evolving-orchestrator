"""Rebuild all old choices. Diagnostic restoration uses hindsight and never enters the paid policy."""

import sys, statistics
from .meter import HERE, OLD, ARMS, LOCAL, read, put, hash_of, Path
from ..eligibility_review import archive
from ..eligibility.blind import R, P
from ..eligibility_confirm import COLUMNS

NAMES = list(R) + list(P) + list(COLUMNS)
EARLY = tuple(range(16)) + tuple(range(32, 48))
LATE = tuple(i + 16 for i in EARLY)


def load(folder, names=NAMES):
    records = {k: read(folder / (k + ".json")) for k in names}
    observed = (
        read(HERE / "measurements.json")
        if (HERE / "measurements.json").exists()
        else {}
    )
    for k, r in records.items():
        if hash_of(r["rows"]) != r["hash"] or len(r["rows"]) != 64:
            raise ValueError("bad table " + k)
        if k in observed:
            if observed[k]["hash"] != r["hash"]:
                raise ValueError("trajectory mismatch " + k)
            r["telemetry"] = observed[k]["telemetry"]
    return records


def calibration(records):
    return {
        k: int(
            statistics.median(
                [v["telemetry"]["actions"][k][2] for v in records.values()]
            )
        )
        for k in ARMS + ("features", "prefix")
    }


def jobs():
    f = read(OLD / "forecast.json")
    claims = read(OLD / "predictions.json")["claims"]
    result = []
    for r, c, x in archive():
        p = f["predictions"][len(result)]
        if [r, c] != [p["row"], p["control"]]:
            raise ValueError("claim changed")
        result.append([*claims[r]["plan"][:2], c, p["decisions"][f["selected"]]])
    return result


def resolve(row, job, withdraw):
    on, off, _ = row
    source, new, control, _ = job

    def action(key):
        k = {"on": on, "off": off}.get(key, key)
        if withdraw and k not in LOCAL:
            k = off
        return k

    a = action(new if source in ("all", on) else on)
    b = action(control)
    return a, b


def route_cost(job):
    source, new, ctrl, _ = job
    return source != "all" or new in ("off", "on") or ctrl in ("off", "on")


def make_report(records):
    z = read(OLD / "final.json")
    previous = read(OLD / "forecast.json")
    prices = calibration(records)
    result = []
    for j, job in enumerate(jobs()):
        trust = job[-1]
        main = 0
        losses = []
        restored = cycles = 0
        regret_next = 0
        for name in COLUMNS:
            rows = records[name]["rows"]
            for i, r in enumerate(rows):
                a, b = resolve(r, job, False)
                main += r[2][b][0][-1] - r[2][a][0][-1]
                initial, other = (a, b) if trust else (b, a)
                actual = r[2][initial][0][6]
                goal = r[2][other][0][6]
                if actual <= goal:
                    continue
                extra = next(k for k, v in enumerate(r[2][other][0]) if v <= goal)
                losses.append(actual - goal)
                cycles += extra * prices[other]
                restored += extra
                if i in EARLY:
                    later = rows[i + 16]
                    next_arm = resolve(later, job, False)[0 if trust else 1]
                    line = later[2][next_arm][0]
                    regret_next += line[6 - extra] - line[6]
        p = previous["predictions"][j]
        if main != sum(z["tests"][p["row"]]["effects"][p["control"]]["gain"]):
            raise ValueError("forecast mismatch")
        result.append(
            dict(
                index=j,
                job=job,
                gain=main,
                category=(
                    ("right" if main > 0 else "mistake")
                    if trust
                    else ("missed" if main > 0 else "saved")
                ),
                losing_paths=len(losses),
                avoidable=sum(losses),
                recovery_queries=restored,
                estimated_cycles=cycles,
                next_forfeited=regret_next,
            )
        )
    return result


def prepare(folder):
    records = load(folder)
    result = make_report(records)
    put(HERE / "effects.json", result)
    put(
        HERE / "measurements.json",
        {k: dict(hash=r["hash"], telemetry=r["telemetry"]) for k, r in records.items()},
    )
    print(calibration(records))
    for tag in ("mistake", "missed", "saved", "right"):
        g = [v for v in result if v["category"] == tag]
        print(
            tag,
            len(g),
            [
                sum(x[k] for x in g)
                for k in ("gain", "losing_paths", "recovery_queries", "next_forfeited")
            ],
        )


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
