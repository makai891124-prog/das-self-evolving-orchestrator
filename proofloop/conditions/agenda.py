"""Planner dispatches its own work orders. Only the plan and public development outcomes feed back."""

from .cases import *

TOOL = {
    "group": "def group(X,Y,u,s): return ONE integer or boolean separating histories with different likely outcomes. You design the measurement. Keep within 6 lines.",
    "pair": "def pair(X,Y,u,s): return TWO DIFFERENT integer action IDs (as a list) for an informative counterfactual replay. May depend on observations. Keep within 7 lines.",
    "decide": "def decide(X,Y,u,s): return an integer action ID for this case. Your proposal competes against all alternatives. Keep within 9 lines.",
    "check": "def check(z): z is a nonempty list of comparisons on a subset of training rows, 1 if the new policy won, -1 if it lost, 0 tied. Return a bool, True to trust the new policy, False to reject. Invent a falsifiable acceptance test. No floats. Up to 7 lines.",
}
BRIEF = """Act as an autonomous research planner. A retained point u and score s from an older goal may help or hurt now. The previous selective strategy protected against downside but missed many wins. Find missing conditions, possible falsifiers and repairs. Tools: group measures an observable distinction, pair constructs a counterfactual choice of actions, decide writes a policy, check invents an acceptance rule for comparisons. You choose what to investigate and how to decompose it. Output ONLY a JSON array of three work orders, each [tool, specific instruction to your coder]. Tool is a string from group, pair, decide, check. Make different, precise, feasible orders. Avoid repeating past work."""
INPUT = """Inputs X and Y are 14 already observed integer coordinate lists and their 14 integer scores, larger scores are better and may all be negative. u is the historical flat list of coordinates and s its integer score. Environment identity unavailable. Actions: 0 discard history, 1 trust and use old record, 2 spend one of four remaining calls rechecking u, 3 switch to a local search tool. """


def tasks(s):
    try:
        a = json.loads(s.strip().strip(chr(96)).removeprefix("json").strip())
        if type(a) == dict:
            a = list(a.items())
        work = []
        for cmd in a:
            if type(cmd) == dict:
                key = cmd.get("tool", cmd.get("name"))
                value = cmd.get("instruction", cmd.get("task"))
            else:
                key, value = cmd
            if key in TOOL and type(value) == str and 1 <= len(value) <= 600:
                work.append([key, value])
        return work[:3]
    except Exception:
        return []


def checked(f, x, key):
    r = interpret(f, *x)
    if key == "pair":
        if (
            type(r) not in (list, tuple)
            or len(r) != 2
            or r[0] == r[1]
            or any(type(a) != int or not 0 <= a < 4 for a in r)
        ):
            raise ValueError("two distinct arm IDs needed")
        return tuple(r)
    if type(r) not in (int, bool) or key == "decide" and r not in range(4):
        raise ValueError("invalid scalar")
    return int(r)


def review(txt, key, rr):
    try:
        f = decode(txt, key)
        if key == "check":
            panels = (
                [1] * 4,
                [-1] * 4,
                [0] * 6,
                [1, -1, 0],
                [1, -1, 1],
                [1] * 8 + [-1] * 3,
            )
            ans = [interpret(f, list(p)) for p in panels]
            if any(type(a) != bool for a in ans):
                raise ValueError("boolean verdict required")
            return dict(accept=ans)
        vals = [checked(f, r["x"], key) for r in rr]
        data = dict(classes=len(set(vals)))
        if key == "pair":
            data["first_vs_second"] = compare(
                [r["loss"][a] for (a, b), r in zip(vals, rr)],
                [r["loss"][b] for (a, b), r in zip(vals, rr)],
            )
        if key == "decide":
            data["vs_forget"] = compare(
                [r["loss"][a] for a, r in zip(vals, rr)], [r["loss"][0] for r in rr]
            )
        if key == "group":
            z = sorted(vals)[len(vals) // 2]
            scores = [diff(r["loss"][2], r["loss"][0]) for r in rr]
            data["net_verify_below_elsewhere"] = [
                sum(s for s, x in zip(scores, vals) if (x < z) == c)
                for c in (True, False)
            ]
        return data
    except Exception as e:
        return dict(error=type(e).__name__ + " " + str(e)[:60])


def run(folder=None):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    saved = {} if folder else read(ROOT31 / "proposals.json")
    d = read(ROOT31 / "practice.json")
    rr = d["episodes"]
    summary = (
        "Previous rechecking vs not doing it, advantages missed, losses avoided and regretted payments: "
        + str(d["contrast"])
        + " Binary search vs direct local tool [wins,losses,ties,duplicates] "
        + str(d["novel"])
    )
    rounds = []
    codes = {}
    for t in range(5):
        instructions = (
            BRIEF
            + " "
            + summary
            + " Recent orders and outcomes "
            + str(rounds[-2:])[-1400:]
        )
        raw = request(
            folder, saved, "p" + str(t), instructions, 32120 + t, 260, 0.22 + t * 0.1
        )
        orders = tasks(raw)
        batch = []
        print("round", t, orders, flush=True)
        for i, (key, goal) in enumerate(orders):
            name = f"job{t}{i}"
            prompt = (
                "Write ONLY "
                + TOOL[key]
                + " "
                + (INPUT if key != "check" else "")
                + "No imports, methods, randomness, floats, division with / or keyword arguments. Work order: "
                + goal
            )
            txt = request(
                folder, saved, name, prompt, 32200 + 10 * t + i, 235, 0.21 + t * 0.08
            )
            report = review(txt, key, rr)
            print(name, key, report, flush=True)
            codes[name] = dict(role=key, report=report)
            batch.append((key, goal, report))
        rounds.append(batch)
    put(ROOT31 / "proposals.json", saved)
    put(ROOT31 / "plans.json", dict(stages=rounds, programs=codes))


if __name__ == "__main__":
    run(GPU if len(sys.argv) > 1 else None)
