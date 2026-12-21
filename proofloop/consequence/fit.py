"""Learn the exchange rate of future improvement against one additional cycle."""

from fractions import Fraction
from .panel import *
from .history import *


def hull(candidates):
    # Coordinates are measured work and terminal loss. Minimize both.
    curve = []
    for p in sorted(candidates, key=lambda d: (d[1], d[0], d[2], d[3])):
        if curve and curve[-1][0] <= p[0]:
            continue
        while len(curve) >= 2:
            x, y = curve[-2:]
            if (x[0] - y[0]) * (p[1] - y[1]) > (y[0] - p[0]) * (y[1] - x[1]):
                break
            curve.pop()
        curve.append(p)
    return curve


def spend(curves, budget):
    chosen = [0] * len(curves)
    cost = sum(c[0][1] for c in curves)
    edges = []
    for j, c in enumerate(curves):
        for z in range(1, len(c)):
            l, r = c[z - 1 : z + 1]
            edges.append((Fraction(l[0] - r[0], r[1] - l[1]), j, z, r[1] - l[1]))
    last = None
    first_blocked = None
    for rate, j, z, increment in sorted(edges, key=lambda x: -x[0]):
        if chosen[j] != z - 1:
            continue
        if cost + increment > budget:
            if first_blocked is None:
                first_blocked = str(rate)
            continue
        cost += increment
        last = str(rate)
        chosen[j] = z
    if cost > budget:
        raise ValueError("no feasible cost")
    return dict(
        selection=[c[z][2:] for c, z in zip(curves, chosen)],
        cycles=cost,
        limit=budget,
        last_upgrade=last,
        first_skipped=first_blocked,
        vertices=[len(c) for c in curves],
    )


def train(blocks, exp, controllers, cap):
    curves = []
    for j in range(len(jobs())):
        trial = options(blocks, j, exp, controllers)
        line = []
        for k, ctrl, sources in trial:
            loss, cycles, *_ = tally(blocks, j, k, ctrl)
            line.append([loss, cycles, k, ctrl, sources])
        curves.append(hull(line))
    return dict(constrained=spend(curves, cap), unpriced=[c[-1][2:] for c in curves])


def old_plan():
    return [[6 if j[3] else 0, "hold", []] for j in jobs()]


def summarize(blocks, schedule):
    rows = [tally(blocks, j, k, t) for j, (k, t, _) in enumerate(schedule)]
    return [sum(col) for col in zip(*rows)]


def compile_training(records):
    exp, controllers = programs()
    stages = []
    for n in (6, 12, 18):
        data = dict(list(records.items())[:n])
        fees = calibration(data)
        on = build(data, False, fees, controllers)
        off = build(data, True, fees, controllers)
        cap = summarize(on, old_plan())[1]
        stage = dict(count=n, fees=fees)
        for name, blocks in [("on", on), ("off", off)]:
            stage[name] = train(blocks, exp, controllers, cap)
            stage[name]["training"] = summarize(
                blocks, stage[name]["constrained"]["selection"]
            )
        stages.append(stage)
    return dict(stages=stages, controls=controllers, experiments=exp)


def replay(folder):
    records = load(folder)
    meter = read(HERE / "measurements.json")
    for k, z in records.items():
        if z["hash"] != meter[k]["hash"]:
            raise ValueError("changed training " + k)
        z["telemetry"] = meter[k]["telemetry"]
    if make_report(records) != read(HERE / "effects.json"):
        raise ValueError("historical drift")
    notes = repair(folder)
    if json.loads(json.dumps(notes)) != read(HERE / "checks.json"):
        raise ValueError("generation drift")
    result = compile_training(records)
    put(HERE / "trained.json", result)
    for s in result["stages"]:
        for k in ("on", "off"):
            cfg = s[k]["constrained"]
            print(
                s["count"],
                k,
                s[k]["training"],
                cfg["cycles"],
                cfg["limit"],
                cfg["last_upgrade"],
                flush=True,
            )


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
