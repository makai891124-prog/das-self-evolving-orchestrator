"""Failure-directed rescheduling. Preserve unsuccessful plans, accept only executable findings."""

from .agenda import *

EXTRA = "counter"


def proposals(raw):
    try:
        jobs = json.loads(raw.strip().strip(chr(96)).removeprefix("json").strip())
        return [
            [v[0], v[1]]
            for v in jobs
            if type(v) == list
            and len(v) >= 2
            and v[0] in [*TOOL, EXTRA]
            and type(v[1]) == str
        ][:3]
    except Exception:
        return []


def evaluate_probe(fn, rr):
    total = Counter()
    for row in rr:
        X, Y, u, s = row["x"]
        v, t = interpret(fn, X, Y, u, s)
        if (
            len(v) != len(u)
            or any(type(a) != int or abs(a) > 1000 for a in v)
            or type(t) != int
            or abs(t) > 1000000
        ):
            raise ValueError("memory shape")
        total.update(n=1, location=int(v != u), score=int(t != s))
    return dict(total)


def recover(folder=None):
    rr = rows()
    first = read(ROOT31 / "plans.json")
    saved = {} if folder else read(ROOT31 / "retry.json")
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    alljobs = dict(first["programs"])
    staged = []
    for it in range(4):
        valid = Counter(
            v["role"] for v in alljobs.values() if "error" not in v["report"]
        )
        roles = [*TOOL, EXTRA]
        lacking = [v for v in roles if valid[v] == 0]
        context = (
            "Previously executed roles "
            + str(dict(valid))
            + ". Missing roles "
            + str(lacking)
            + ". Direct decision lost 138 vs won 113. Need refutable tests. Propose genuinely new orders. No status reports. "
        )
        prompt = (
            BRIEF
            + " New tool counter rewrites the stored record to challenge whether its content matters. "
            + context
            + " Prior attempt "
            + str(staged[-1:])[-620:]
        )
        raw = request(
            folder, saved, "r" + str(it), prompt, 33010 + it, 265, 0.31 + 0.14 * it
        )
        jobs = proposals(raw)
        assigned = [(k, v, "planner") for k, v in jobs]
        for role in lacking:
            if not any(role == k for k, v in jobs):
                assigned.append(
                    (
                        role,
                        "Define your own falsifier of unwarranted confidence.",
                        "missing",
                    )
                )
        print(it, lacking, assigned, flush=True)
        batch = []
        for j, (key, goal, why) in enumerate(assigned):
            name = f"next{it}{j}"
            spec = TOOL.get(
                key,
                "def counter(X,Y,u,s): return a pair (altered_u,altered_s), a negative control that alters historical data. Use integer coordinates within +/-1000 and score within +/-1000000. No other outputs.",
            )
            prompt = (
                "Write ONLY "
                + spec
                + " "
                + (INPUT if key != "check" else "")
                + " No imports, floats, /, calls with keywords, methods, randomness or lambda. "
                + goal
                + " Last failures "
                + str([v["report"] for v in alljobs.values() if v["role"] == key])[
                    -375:
                ]
            )
            txt = request(
                folder, saved, name, prompt, 33050 + 10 * it + j, 236, 0.15 + 0.14 * it
            )
            try:
                result = (
                    evaluate_probe(decode(txt, key), rr)
                    if key == EXTRA
                    else review(txt, key, rr)
                )
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:65])
            alljobs[name] = dict(role=key, report=result)
            batch.append(dict(id=name, role=key, goal=goal, source=why, result=result))
            print(name, key, result, flush=True)
        staged.append(batch)
    put(ROOT31 / "retry.json", saved)
    put(ROOT31 / "recovery.json", dict(programs=alljobs, stages=staged))


if __name__ == "__main__":
    recover(GPU if len(sys.argv) > 1 else None)
