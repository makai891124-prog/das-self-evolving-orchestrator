"""After three blocks, evolve a rule for refusing dynamic interventions."""

from .consequence.economy import *
from .eligibility.propose import SYSTEM
from hashlib import sha256
import ast
from itertools import combinations
from copy import deepcopy


def simplify(cache):
    # Remove conjuncts without inventing new numerical thresholds.
    tried = set()
    for key, record in cache.items():
        try:
            tree = parse(record["text"], "keep")
        except (ValueError, SyntaxError):
            continue
        clauses = [
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And)
        ]
        for i, node in enumerate(clauses):
            if len(node.values) > 5:
                continue
            for count in range(1, len(node.values)):
                for subset in combinations(range(len(node.values)), count):
                    f = deepcopy(tree)
                    target = [
                        n
                        for n in ast.walk(f)
                        if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And)
                    ][i]
                    target.values = [target.values[j] for j in subset]
                    src = ast.unparse(f)
                    if src in tried:
                        continue
                    tried.add(src)
                    yield "drop_" + key + "_" + str(i) + "_" + "-".join(
                        map(str, subset)
                    ), src


def decisions(mode):
    p = read(HERE / "policy.json")["stages"][-1][mode]["selection"]
    reports = [
        read(HERE / (k + ".json"))["strategies"]["18_" + mode + "_paid"]["jobs"]
        for k in "rps"
    ]
    data = {}
    for j, (_, rule, _) in enumerate(p):
        if rule == "hold":
            continue
        data[j] = [[x[6], x[7], x[4] + x[7]] for x in [r[j] for r in reports]]
    return data


def apply_critic(src, h):
    if src == "always":
        return True
    if src == "never":
        return False
    v = run(code(src, "keep"), *[list(col) for col in zip(*h)])
    if type(v) != bool:
        raise TypeError("return bool")
    return v


def assess(src, records):
    totals = [0] * 3
    for case in records:
        for i, (a, b, c) in enumerate(case):
            x = case[:i] + case[i + 1 :]
            keep = apply_critic(src, x)
            if keep != apply_critic(src, x[::-1]):
                raise ValueError("depends on order")
            if keep:
                totals[i] += a - b + c
        apply_critic(src, case)
    return totals


def evolve(dest=None):
    records = {m: decisions(m) for m in ["on", "off"]}
    distinct = sorted(
        set(
            tuple(tuple(z) for z in x)
            for pool in records.values()
            for x in pool.values()
        )
    )
    if dest:
        from orchestrator.adapt_history import local_request

        dest.mkdir(parents=True, exist_ok=True)
    cache = {} if dest else read(HERE / "critics.json")
    pool = {s: assess(s, distinct) for s in ["always", "never"]}
    failures = {}
    for i in range(7):
        key = str(i)
        msg = (
            "Write def keep(r,c,d): decide whether to repeat a self-repair or adaptation in a future collection. Each input is a FLAT list of integers, one per past collection. r is recovery of quality, c is the quality sacrificed on later tasks by diversion of queries, d signed further skill effect on later tasks with equal queries. All were measured in the same units, larger c is worse. Return a boolean. A zero for c occurs without borrowing. A new table can reverse previous gains. Here are records grouped as (recovered,cost,further) per collection: "
            + str(distinct[:5])
            + ". Prior rules realized these gains in held-out groups "
            + str(list(pool.values())[-3:])
            + ". Invent a transferable criterion. No fractions, no floats, no constants tied to a particular collection. Only code."
        )
        args = (SYSTEM, msg, 199921 + i, 192, 0.11 + i * 0.109)
        sig = sha256(json.dumps(args).encode()).hexdigest()
        if dest:
            path = dest / (key + ".json")
            text = local_request(path, *args).replace("\r", "")
            cache[key] = dict(text=text, sha=sig, utc=read(path)["utc"])
        if cache[key]["sha"] != sig:
            raise ValueError("review drift")
        try:
            pool[key] = assess(cache[key]["text"], distinct)
        except Exception as e:
            failures[key] = type(e).__name__
        if dest:
            print(key, pool.get(key, failures.get(key)), flush=True)
    if dest:
        put(dest / "critics.json", cache)
    original = max(pool, key=lambda k: (min(pool[k]), sum(pool[k])))
    derived = {}
    for name, program in simplify(cache):
        try:
            pool[name] = assess(program, distinct)
            derived[name] = program
        except Exception as e:
            failures[name] = type(e).__name__
    chosen = max(pool, key=lambda k: (min(pool[k]), sum(pool[k])))
    src = cache[chosen]["text"] if chosen in cache else derived.get(chosen, chosen)
    schedules = {}
    for m, history in records.items():
        plan = read(HERE / "policy.json")["stages"][-1][m]["selection"]
        for j, x in history.items():
            if not apply_critic(src, x):
                plan[j][1] = "hold"
        schedules[m] = plan
    return dict(
        initial=original,
        selected=chosen,
        program=src,
        gains=pool,
        invalid=failures,
        distinct=len(distinct),
        schedule=schedules,
    )


if __name__ == "__main__":
    d = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    result = evolve(d)
    put((d or HERE) / "revision.json", result)
    print(result["selected"], result["program"])
