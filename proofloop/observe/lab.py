"""Generate or deterministically audit feedback. Learned text is never imported as Python."""

import json, hashlib, sys
from pathlib import Path
from .journal import capture, read, HERE, put
from ..summit.program import parse, run

SYSTEM = "Propose ONE Python function and no explanation. At most 9 lines. Restricted integer Python only. + - * // %, comparisons, if, loops, list comprehensions. Allowed calls are sum min max abs len range sorted zip enumerate all any int list set reversed. No imports, division /, **, floats, annotations, keywords, lambda, recursion or globals. Use small integers below 1 billion. Use the given function name."
TASKS = {
    "sense": "Design your own observable to guide the NEXT experiment. Name the function sense. Choose any subset of the ports as named parameters. Return ONE integer score for the candidate q. Lower scores should lead to discovery of smaller unseen loss. Construct any relation you need. Be sensitive to rare extremes.",
    "bid": "Design an observable for which series needs an extra block of 6 paid probes after 12. Name it bid. Choose parameters among x,y only. Larger integer should predict MORE future improvement in best loss. Must work for any length from 4 through 17. There is no known goal value.",
    "cost": "Design def cost(r): positive or zero integer estimate of a customary price per extra label from an empirical record r of 15 nonincreasing best losses after each additional observation. No known price. Return zero if flat. Adding an offset to all losses should not matter. Changing the unit should scale the answer. A single irregular improvement is common.",
    "falsify": "Design def falsify(y): counterfactual intervention that can reveal spurious dependence on observed labels or order. Output a NEW list of equal length preserving every value and frequency. Disturb the original pairing. Do not use external randomness.",
    "judge": "Design def judge(a,b,c,d): decide whether to accept a over b. a,b are paired lists of terminal losses, c,d are their paired query counts. Return Boolean. No exchange rate exists. Resist a lucky outlier or changes in units, reject equal performance and extra costs without a benefit. Accept a strict Pareto gain when the alternative is never better.",
}


def bind(fn, **env):
    keys = [v.arg for v in fn.args.args]
    if not keys or len(keys) != len(set(keys)) or not set(keys) <= env.keys():
        raise ValueError("unknown ports")
    return run(fn, *(env[k] for k in keys))


def evaluate(k, src, data):
    f = parse(src, k)
    if k in ("sense", "bid"):
        hits = 0
        compared = 0
        obs = []
        for x, y, Q, z in data:
            if k == "sense":
                s = [bind(f, x=x, y=y, q=q) for q in Q]
                if any(type(v) != int for v in s):
                    raise ValueError("integer score required")
                for i in range(len(s)):
                    for j in range(i):
                        if z[i] != z[j]:
                            compared += 1
                            hits += (s[i] - s[j]) * (z[i] - z[j]) > 0
                obs.extend(s)
            else:
                v = bind(f, x=x, y=y)
                if type(v) != int:
                    raise ValueError("integer bid required")
                obs.append(v)
        if k == "sense":
            return [
                hits,
                {"correct_order": hits, "of": compared, "unique": len(set(obs))},
            ]
        return [len(set(obs)), {"unique": len(set(obs)), "first": obs[:6]}]
    if k == "falsify":
        cases = [list(range(n)) for n in range(4, 19)] + [
            [2] * 7,
            [1, 1, 0, 1],
            [8, 2, 2, 3, 0, 2],
        ]
        changes = []
        for y in cases:
            z = run(f, y)
            if (
                type(z) != list
                or sorted(y) != sorted(z)
                or any(type(t) != int for t in z)
            ):
                raise ValueError("lost labels for " + str(y))
            changes.append(sum(i != j for i, j in zip(y, z)))
        return [
            sum(changes),
            dict(displaced=sum(changes), example=run(f, [4, 0, 2, 3, 7])),
        ]
    if k == "cost":
        rows = [
            [500] * 15,
            [980 - 42 * i for i in range(15)],
            [910] * 5 + [210] * 10,
            [500, 480, 440, 440, 430] + [400] * 10,
        ]
        vals = [run(f, v) for v in rows]
        if any(type(v) != int or v < 0 for v in vals):
            raise ValueError("nonnegative integer")
        checks = [vals[0] == 0, vals[1] == 42, vals[2] > 0, vals[3] > 0]
        for r, v in zip(rows, vals):
            checks.extend(
                [
                    run(f, [t + 321 for t in r]) == v,
                    abs(run(f, [7 * t for t in r]) - 7 * v) < 7,
                ]
            )
        return [
            sum(checks),
            dict(passed=sum(checks), of=len(checks), flat_linear_jump_noisy=vals),
        ]
    tests = [
        ([1, 1], [2, 1], [8, 8], [8, 8], True),
        ([1, 1], [1, 1], [8, 8], [8, 8], False),
        ([1, 1], [1, 1], [7, 8], [8, 8], True),
        ([1, 2], [1, 1], [8, 8], [8, 8], False),
        ([0, 9, 9], [100, 1, 1], [9] * 3, [9] * 3, False),
        ([2, 1], [1, 1], [8, 9], [8, 8], False),
    ]
    miss = []
    for a, b, c, d, e in tests:
        for u, v in [(1, 1), (7, 2)]:
            for s in [1, -1]:
                actual = run(
                    f,
                    [x * u for x in a[::s]],
                    [x * u for x in b[::s]],
                    [x * v for x in c[::s]],
                    [x * v for x in d[::s]],
                )
                if actual is not e:
                    miss.append((a, b, c, d, e))
    return [24 - len(miss), dict(passed=24 - len(miss), of=24, first_failure=miss[:1])]


def runlab(folder, fresh=None, rounds=7):
    data = capture(folder)
    failures = read(HERE / "failures.json")
    context = (
        "Earlier failures as pairs for min/max, each [gain vs earlier method or matched placebo, exact optima]: "
        + str(failures)
        + ". Latest timing rule lost to matched placebo. Only observed numerical events available: x paid positions as a rectangular list of rows, y their losses in time order, q a single proposed new position (list). Values 0..100, dimensions 2..30, history length 4..17. Lower loss is better. No domain names or hidden targets. "
    )
    rows = read(HERE / "programs.json") if fresh is None else {}
    if fresh is not None:
        from orchestrator.adapt_history import local_request

        fresh.mkdir(exist_ok=True, parents=True)
    history = {k: [] for k in TASKS}
    for i in range(rounds):
        for j, (k, task) in enumerate(TASKS.items()):
            old = history[k]
            feedback = [max(old, key=lambda t: t[0]), old[-1]] if old else []
            msg = (
                context
                + task
                + "\nFeedback [score, diagnostics, source] from best and latest attempts: "
                + str(feedback)
                + "\nRepair the first failure if any. If stalled or passed propose a different algorithm. Keep integer outputs bounded. One function only."
            )
            key = k + str(i)
            params = dict(
                system=SYSTEM,
                prompt=msg,
                seed=164561 + 5 * i + j,
                cap=330,
                temperature=0.20 + 0.11 * (i % 6),
            )
            digest = hashlib.sha256(
                json.dumps(params, sort_keys=True).encode()
            ).hexdigest()
            if fresh is not None:
                p = fresh / (key + ".json")
                src = local_request(
                    p, SYSTEM, msg, params["seed"], 330, params["temperature"]
                ).replace("\r", "")
                rows[key] = dict(text=src, digest=digest, utc=read(p)["utc"])
            if rows[key]["digest"] != digest:
                raise ValueError("divergence " + key)
            src = rows[key]["text"]
            try:
                score, diag = evaluate(k, src, data)
            except Exception as ex:
                score, diag = -1, type(ex).__name__ + ":" + str(ex)[:80]
            history[k].append([score, diag, src[:550]])
            if fresh is not None:
                (fresh / "feedback.json").write_text(json.dumps(history))
                print(key, score, flush=True)
    if fresh is not None:
        put(fresh / "programs.json", rows)
    return history


if __name__ == "__main__":
    h = runlab(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
    for k, v in h.items():
        print(k, [row[0] for row in v])
