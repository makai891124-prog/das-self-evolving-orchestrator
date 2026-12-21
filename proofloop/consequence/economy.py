"""Learn in units of realized progress under a shared work constraint, including repayment."""

from .fit import *
from .borrow import borrow, invent
from functools import lru_cache
from itertools import permutations
import ast


@lru_cache(None)
def charge(s, x, u, v):
    return borrow(s, x, u, v)


def active(book, j, withdraw, fees, k, src):
    job = jobs_cached()[j]
    total = [0] * 10
    lead = int(k == 0)
    for rec in book.values():
        rows = rec["rows"]
        for i, h in zip(EARLY, LATE):
            r, t = rows[i], rows[h]
            ab = resolve(r, job, withdraw)
            cd = resolve(t, job, withdraw)
            first, alt = ab[lead], ab[1 - lead]
            base = cd[lead]
            # The first six calls are already paid. The program sees only paid progress
            # and the two historic prices, never the second trace or regret.
            paid = r[2][first][1][6]
            m = (
                0
                if first == alt
                else charge(src, paid, fees[first] // 10000, fees[alt] // 10000)
            )
            switch = m > 0 and r[2][alt][1][m] > paid
            last = cd[1 - lead] if switch else base
            early_result = min(r[2][first][0][6], r[2][alt][0][m])
            later = t[2][last][0][6 - m]
            c = 6 * fees[first] + m * fees[alt] + (6 - m) * fees[last]
            external = (
                6 * (first not in LOCAL)
                + m * (alt not in LOCAL)
                + (6 - m) * (last not in LOCAL)
            )
            values = [
                early_result + later,
                c,
                external,
                later,
                t[2][base][0][6] - later,
                int(switch),
                r[2][first][0][6] - early_result,
                later - t[2][last][0][6],
                m,
                int(m > 0),
            ]
            for l, x in enumerate(values):
                total[l] += x
    return total


@lru_cache(None)
def jobs_cached():
    return jobs()


def models():
    d = invent()
    if json.loads(json.dumps(d)) != read(HERE / "refunds.json"):
        raise ValueError("changed recourse")
    repairs = {}
    for i, (src, diag) in enumerate(d):
        if (
            "error" not in diag
            and len(diag["outputs"]) > 1
            and src not in repairs.values()
        ):
            repairs["r" + str(i)] = src
    # Keep the model's evidence partitions. Let outcomes refute its assignment of
    # repayment quantities by testing every permutation of its constant leaves.
    for label, src in list(repairs.items()):
        tree = parse(src, "recover")
        leaves = [n for n in ast.walk(tree) if isinstance(n, ast.Return)]
        if (
            not all(isinstance(n.value, ast.Constant) for n in leaves)
            or len(leaves) > 4
        ):
            continue
        original = tuple(n.value.value for n in leaves)
        for i, order in enumerate(sorted(set(permutations(original)))):
            if order == original:
                continue
            for n, v in zip(leaves, order):
                n.value = ast.Constant(value=v)
            repairs[label + "_" + str(i)] = ast.unparse(tree)
    return repairs


def simulate(data, blocks, withdraw, fees, j, k, rule, repairs):
    if rule in repairs:
        return active(data, j, withdraw, fees, k, repairs[rule])
    a = tally(blocks, j, k, rule)
    return a + [0] * 4


def column_sum(rows):
    return [sum(col) for col in zip(*rows)]


def program_run(data, blocks, withdraw, fees, plan, repairs):
    return [
        simulate(data, blocks, withdraw, fees, j, k, t, repairs)
        for j, (k, t, _) in enumerate(plan)
    ]


def fit_budget(records):
    proposed = read(HERE / "trained.json")
    repairs = models()
    result = []
    for phase in proposed["stages"]:
        n = phase["count"]
        rows = dict(list(records.items())[:n])
        fees = phase["fees"]
        banks = [build(rows, b, fees, proposed["controls"]) for b in (False, True)]
        budget = summarize(banks[1], old_plan())[1]
        study = dict(tables=n, fees=fees)
        for b, mode in enumerate(("on", "off")):
            bank = banks[b]
            all_curves = []
            no_repair = []
            for j in range(len(jobs())):
                base = options(bank, j, proposed["experiments"], proposed["controls"])
                opts = base + [(k, s, ["recourse"]) for k in (0, 6) for s in repairs]
                line = []
                for k, ctrl, sources in opts:
                    loss, cycles, *_ = simulate(
                        rows, bank, bool(b), fees, j, k, ctrl, repairs
                    )
                    line.append([loss, cycles, k, ctrl, sources])
                all_curves.append(hull(line))
                no_repair.append(hull(line[: len(base)]))
            plan = spend(all_curves, budget)
            no = spend(no_repair, budget)
            free = [c[-1][2:] for c in all_curves]
            plan.update(no_repair=no["selection"], unconstrained=free)
            plan["training"] = column_sum(
                program_run(rows, bank, bool(b), fees, plan["selection"], repairs)
            )
            study[mode] = plan
        result.append(study)
    return dict(stages=result, controls=proposed["controls"], repairs=repairs)


if __name__ == "__main__":
    data = load(Path(sys.argv[1]))
    expected = read(HERE / "measurements.json")
    for k in data:
        data[k]["telemetry"] = expected[k]["telemetry"]
    out = fit_budget(data)
    for stage in out["stages"]:
        for mode in ["on", "off"]:
            p = stage[mode]
            print(
                stage["tables"],
                mode,
                p["training"],
                sum(r[1].startswith("r") for r in p["selection"]),
                p["limit"],
                p["last_upgrade"],
                flush=True,
            )
    put(HERE / "policy.json", out)
