"""Post-release timing audit. CPU-side interpreter, excluding the held-out data loader."""

from .lifetimes.blind import *
from time import perf_counter_ns, process_time_ns
from statistics import median
import json, sys


def shortlist(f, row, history, plan, rule, critics):
    # Specialize the learned single-record witness, preserving the original action clock.
    task = row[3]
    paid = start(task, row[4], row[5])[0]
    X, Y = [rankvec(x) for y, x in paid], [scalar(y) for y, x in paid]
    k, h = plan[0].split("_")
    if h != "14" or 1 in plan[1:]:
        raise ValueError("unsupported plan")
    use = decide(
        plan, {plan[0]: interpret(critics[k], X + [history[0]], Y + [history[1]])}
    )
    j = representative(Y, rule)
    state, q, _ = step(f, X[j], Y[j], 13, [])
    path = []
    for t in range(14, 18):
        if t == 14 and use == 2:
            q = [z / 200 for z in history[0]]
        v, z = task.buy(q)
        paid.append((v, z))
        path.append(tuple(round(a, 8) for a in z))
        state, q, _ = step(f, rankvec(z), scalar(v), t, state)
    return dict(loss=task.finish(paid), path=path, memory=state, action=use)


def audit(cache):
    f = policies()[0]
    plan = read(HOME / "policy.json")["selected"]
    rule = read(HOME / "plan.json")["rule"]["chosen"]
    critics = tests()
    xy = tables(cache, FRESH30, read(HOME / "tables.json")["sources"])[1]
    counts = Counter()
    for tag in ("bits", "bbob", "tables"):
        for off in (False, True):
            history = {}
            for day in range(6):
                for row in series(tag, xy, off, day):
                    k = row[1]
                    old = history.get(k)
                    real = roll(f, row, old, plan)
                    if day:
                        fast = shortlist(f, row, old, plan, rule, critics)
                        if not all(real[key] == fast[key] for key in real):
                            raise ValueError("compression")
                        counts[tag] += 1
                    history[k] = real["memory"]
    print("matched", counts, flush=True)


def run(cache):

    audit(cache)
    rule = read(HOME / "plan.json")["rule"]["chosen"]
    critics = tests()
    f = policies()[0]
    plan = read(HOME / "policy.json")["selected"]
    xy = tables(cache, FRESH30, read(HOME / "tables.json")["sources"])[1]
    doc = {}
    for tag in ("tables", "bbob", "bits"):
        examples = []
        for off in [False, True]:
            u = list(series(tag, xy, off, 0))
            for day in [1, 3]:
                for r0, r in zip(u, series(tag, xy, off, day)):
                    examples.append((r, execute30(f, r0)["memory"]))

        def block(mode):
            scores = []
            for r, m in examples:
                if mode in ("near", "original", "equal"):
                    scores.append(solve(mode, r[3], False, r[2], r[4])[0])
                elif mode == "short":
                    scores.append(shortlist(f, r, m, plan, rule, critics)["loss"])
                else:
                    scores.append(
                        roll(f, r, m, plan if mode == "selected" else ["", mode, mode])[
                            "loss"
                        ]
                    )
            return scores

        modes = ["near", "equal", "original", 0, 1, 2, "selected", "short"]
        times = defaultdict(list)
        refs = {mode: block(mode) for mode in modes}
        for j in range(len(modes)):
            for mode in modes[j:] + modes[:j]:
                t = perf_counter_ns()
                c = process_time_ns()
                v = block(mode)
                dt, dc = perf_counter_ns() - t, process_time_ns() - c
                assert v == refs[mode]
                times[mode].append([dt, dc])
        record = {}
        for mode, trials in times.items():
            wall, cpu = zip(*trials)
            record[str(mode)] = dict(
                episodes=len(examples),
                replicates=len(modes),
                wall_us=round(median(wall) / len(examples) / 1000, 2),
                cpu_us=round(mean(cpu) / len(examples) / 1000, 2),
            )
        doc[tag] = record
        print(tag, {m: v["wall_us"] for m, v in record.items()}, flush=True)
    return doc


if __name__ == "__main__":
    from .lifetimes import blind

    cached = tests()
    with patch.object(blind, "tests", lambda: cached):
        print(json.dumps(run(Path(sys.argv[1])), indent=2))
