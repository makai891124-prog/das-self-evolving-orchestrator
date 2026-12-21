"""Development on frozen v20 banks. Generation and archived replay share all evaluations."""

import json, sys
from pathlib import Path
from functools import lru_cache
from collections import Counter
from ..horizon import events as e
from ..horizon.evolve import request, streams, read, put
from ..horizon.revision import programs
from ..horizon.settle import record
from ..horizon_confirm import digest
from ..summit.program import parse, run

HERE = Path(__file__).resolve().parent
OLD = e.ROOT


def history(cache):
    if digest() != read(OLD / "second_lock.json"):
        raise ValueError("source drift")
    batches = []
    for tag, where in [
        ("r", "plants"),
        ("p", "blind"),
        ("d", "blind"),
        ("confirmation", "fourth"),
    ]:
        doc = read(OLD / (tag + ".json"))
        bank = {}
        for k, info in doc["sources"].items():
            rows = read(cache / where / (k + ".json"))["rows"]
            if e.hash_of(rows) != info["trace"]:
                raise ValueError("training mismatch")
            bank[k] = dict(rows=rows, telemetry=doc["telemetry"][k])
        batches.append(bank)
    return batches


def origin(data):
    first, designs = programs()
    route_no, choice = divmod(336, len(designs))
    train = streams(data[-1])
    case = record(train[route_no], *designs[choice])
    if case["totals"]["net"] != -62007 or case["prefix"][1]["work"] != 0:
        raise ValueError("missing counterexample")
    return dict(
        program=designs[choice][0],
        withdrawn=route_no >= 6,
        comparison=choice,
        at2=case["prefix"][1],
        first_cost=next(i + 1 for i, v in enumerate(case["receipt"]["c"]) if v),
        first_loss=next(i + 1 for i, v in enumerate(case["receipt"]["g"]) if v),
        balance=case["totals"]["net"],
        actions=case["receipt"]["actions"],
        original=first[1],
        zero_input_actions=e.balance(e.act(train[0], first[1], first[2], blank=True))[
            "actions"
        ],
    )


def forks(group):
    return [
        r
        for i in (14, 23)
        for w in (False, True)
        for r in e.routes(e.bank(group, i, w))
    ]


def intervention(text):
    a = json.loads(text.strip().strip(chr(96)).removeprefix("json").strip())
    if type(a) != list or len(a) > 20:
        raise ValueError("protocol")
    for p in a:
        if type(p) != list or len(p) != 3 or not all(type(x) == int for x in p):
            raise ValueError("schema")
        if not (0 <= p[0] < 48 and 0 <= p[1] < 7 and 0 <= p[2] < 7):
            raise ValueError("range")
    return [p for p in a if p[1] != p[2]]


def measure(src, stories):
    result = []
    for group in stories:
        margin = cost = contrast = effect = changes = 0
        stops = []
        for route in group:
            path = e.balance(e.act(route, src, 0))
            blank = e.balance(e.act(route, src, 0, blank=True))
            margin += sum(path["g"])
            cost += sum(path["c"])
            contrast += blank["loss"] - path["loss"]
            effect += int(path["loss"] != blank["loss"])
            changes += sum(x != 0 for x in path["actions"])
            stops.append(path["stop"])
        result.append([margin, cost, contrast, effect, changes, stops.count(None)])
    return result


def requests(data, folder=None):
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    cache = {} if folder else read(HERE / "generations.json")
    o = origin(data)
    feedback = "Joint effects could still change in the old policy. On blank evidence it repeatedly spent one query on A."
    generated = {}
    designs = {}
    rejected = {}
    stages = []
    stories = []
    for t, bank in enumerate(data):
        stories.append(forks(bank))
        key = f"probe{t}"
        reason = f"An apparently equal ledger was wrong by {o['balance']}. It first spent extra CPU at block {o['first_cost']} and first lost at block {o['first_loss']}. "
        prompt = (
            reason
            + feedback
            + " Choose interventions for learning which actions can still have different effects. Output only a JSON list of 8 triples [block,i,j]. Each triple selects an integer block from 0 to 47 and two distinct integer allocations i,j from 0 to 6. Use varied possible continuations."
        )
        s = request(folder, cache, key, prompt, 210910 + t, 178, 0.32 + 0.12 * t)
        try:
            designs[key] = intervention(s)
        except Exception as exc:
            rejected[key] = type(exc).__name__
        for j in range(4):
            key = f"actor{t}_{j}"
            q = (
                reason
                + feedback
                + " Output only def use(x,y,a,b,t,d,k): Seven integers. Paid gains x,y from A,B, actual calls a,b, elapsed blocks t, domain changes d, initial A budget k=0. Return a single integer 0 to 6 queries for A, B gets the rest. Or -1 for irreversible reversion to B. A blank experiment suppresses x,y,a,b but shares the same code. Find a useful real intervention vs always B. "
                + [
                    "Learn from absence of progress.",
                    "Limit damage after changes of domain.",
                    "Experiment with brief exploration and a stopping rule.",
                    "Avoid reacting the same way to every signal.",
                ][j]
                + " Use short integer comparisons with at most 3 ifs. No division. No commentary."
            )
            src = request(
                folder, cache, key, q, 219610 + t * 4 + j, 163, 0.14 + j * 0.19
            )
            try:
                measure(src, stories)
                if src in generated.values():
                    raise ValueError("repeated")
                generated[key] = src
            except Exception as exc:
                rejected[key] = type(exc).__name__
            if folder:
                print(key, rejected.get(key, "accepted"), flush=True)
        summary = {}
        rank = []
        for name, src in generated.items():
            try:
                res = measure(src, stories)
            except Exception:
                continue
            summary[name] = res
            if sum(v[3] for v in res) > 0:
                rank.append(
                    (
                        min(v[0] for v in res),
                        sum(v[0] for v in res),
                        sum(v[2] for v in res),
                        -sum(v[1] for v in res),
                        name,
                    )
                )
        rank.sort(reverse=True)
        if rank:
            r = summary[rank[0][-1]]
            feedback = (
                "Last best gains vs B per collection "
                + str([v[0] for v in r])
                + ". Gains vs blank "
                + str([v[2] for v in r])
                + ". Improve the worst net gain. "
            )
        else:
            feedback = "All prior programs failed to change any observed loss when feedback was removed. Try a different experiment. "
        stages.append(dict(summary=summary, best=rank[:3], feedback=feedback))
        if folder:
            print(t, feedback, len(designs.get(f"probe{t}", [])), flush=True)
    if folder:
        put(folder / "generations.json", cache)
    return dict(origin=o, experiments=designs, stages=stages, invalid=rejected)


if __name__ == "__main__":
    folder = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    decision = requests(history(Path(sys.argv[1])), folder)
    put((folder or HERE) / "lab.json", decision)
    print(decision["stages"][-1]["best"])
