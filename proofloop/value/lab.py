"""Replay generated proposals or issue fresh requests in an empty local audit directory."""

from pathlib import Path
import json, sys

HERE = Path(__file__).resolve().parent


def local_request(path, system, prompt, seed, cap, temperature):
    if fresh:
        from orchestrator.adapt_history import local_request as generate

        return generate(path, system, prompt, seed, cap, temperature)
    item = archive[
        path.stem.rstrip("0123456789")
        + "."
        + path.stem.lstrip("abcdefghijklmnopqrstuvwxyz")
    ]
    obj = dict(
        system=system, prompt=prompt, seed=seed, cap=cap, temperature=temperature
    )
    if (
        hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()
        != item["digest"]
    ):
        raise ValueError("prompt divergence " + path.stem)
    return item["text"]


from proofloop.summit.program import run, parse
from random import Random
import hashlib

records = json.loads((HERE.parent / "reobserve/replication.json").read_bytes())
g = [-d for r in records.values() for d in r["contrasts"]]
assert len(g) == 47 and sum(x < 0 for x in g) == 23
system = "Return only one Python function. Restricted Python integer operations + - * // %, abs min max sum range len sorted zip enumerate all any int, list comprehensions, if, for, indexing. NO imports, strings, floats, /, **, lambda, kwargs, markdown, recursion. Use 2 to 8 lines. All values must have absolute value <= 1 billion."
context = (
    "A prior policy replaced a reference action on 47/1024 episodes. Signed reductions in terminal loss: "
    + str(g)
    + ". The other 977 had identical decisions. Moving all scores by a constant changed no ranking. Need independent learning; do not call libraries. "
)
tasks = {
    "worth": "Invent def worth(g,c): a Boolean acceptance test of an observation given equal-length lists g of signed terminal improvements over a reference and c of incremental observation costs in the SAME units, paid even if the action did not change. Value stability and cost. No other inputs. Reject harmful or empty changes.",
    "weight": "Discover def weight(x,y): a scalar nonnegative integer measuring how useful ONE raw coordinate x is to predict losses y from observations. x,y lists of 4..18 integers 0..100. High association in either direction is useful; constant and shuffled coordinates should have little influence. No floating math.",
    "point": "Invent def point(x,y,q): integer prediction of unseen loss on one axis. x and y are aligned lists of previously observed positions and losses, each 0..100. q integer 0..100 is a new position. Minimize prediction error even beyond the observed range. Handle all equal x. Learn your own predictive rule.",
    "price": "Invent def price(g,c): scalar integer utility of measuring information. g and c are lists of signed gains and nonnegative observation costs in the same units, one item per trial. Larger is better. Changes with no benefit should not count as knowledge. Avoid celebrating a single lucky outlier. Handle ties.",
}


def grade(k, s):
    f = parse(s, k)
    if k in ["weight", "point"]:
        r = Random(180801)
        acc = 0
        for j in range(20):
            x = [r.randrange(10, 90) for _ in range(8)] if j else [50] * 8
            y = [v if j % 2 else 100 - v for v in x]
            if k == "weight":
                a, b, z = [run(f, w, y) for w in [x, r.sample(x, len(x)), [2] * len(x)]]
                if not all(type(q) == int and q >= 0 for q in (a, b, z)):
                    raise ValueError("nonnegative integers")
                acc += a > max(b, z)
            else:
                q = 100 if j % 3 else 0
                ans = run(f, x, y, q)
                if type(ans) != int:
                    raise ValueError("integer")
                acc += abs(ans - (q if j % 2 else 100 - q))
        return (
            "predictive_axis_wins_out_of_20"
            if k == "weight"
            else "sum_absolute_errors_lower_better",
            acc,
        )
    tests = [
        (g, [0] * len(g)),
        ([0] * 5, [1] * 5),
        ([7] * 8, [1] * 8),
        ([1] * 8, [3] * 8),
        ([0] * 4, [0] * 4),
        ([99, -25, -30, -50], [2] * 4),
        ([2, 3, -1, 4], [1] * 4),
    ]
    result = [run(f, *t) for t in tests]
    if not all(type(x) == (bool if k == "worth" else int) for x in result):
        raise ValueError("wrong type")
    return result


def revisit(out):
    from random import Random

    results = {}
    for kind, task in [
        (
            "weight",
            tasks["weight"]
            + " Return an integer dependence statistic. Translate both series by arbitrary offsets without changing the statistic. Reversing the sign of either variable must not change strength. Do not use division except //. No powers with **.",
        ),
        (
            "need",
            "Invent def need(y): return a small nonnegative integer index of whether it is worth paying to observe more. y is a list of normalized losses (0..1000) observed in time order. Lower loss is better. Number of samples 4 to 17. Include temporal dynamics of improvements. Give an informative score, not a fixed cutoff. It must work on all equal values. Cost threshold will be calibrated from realized terminal outcomes.",
        ),
    ]:
        history = []
        for i in range(13, 19):
            msg = (
                task
                + "\nPropose a different mechanism if prior attempts stall. Here is your best so far and latest diagnostics.\n"
                + str(
                    [max(history, key=lambda t: t[0]), history[-1]] if history else []
                )
                + "\nOne function only."
            )
            s = local_request(
                out / (kind + str(i) + ".json"),
                system,
                msg,
                362791 + 2 * i + (kind == "need"),
                360,
                0.17 + 0.115 * (i - 13),
            )
            try:
                f = parse(s, kind)
                if kind == "weight":
                    xs = [1, 2, 4, 6, 9, 14, 21]
                    vals = [
                        run(f, x, y)
                        for x, y in [
                            (xs, xs),
                            (xs, [40 - t for t in xs]),
                            ([5] * 7, xs),
                            (xs, [5] * 7),
                            (xs, [t + 15 for t in xs]),
                            (xs, [6, 21, 1, 2, 14, 4, 9]),
                        ]
                    ]
                    a, b, c, d, e, h = vals
                    score = (
                        sum([a == b > 0, c == 0, d == 0, a == e > 0, min(a, b) > h])
                        + grade(kind, s)[1]
                    )
                    info = dict(
                        aligned=a,
                        reverse=b,
                        constant=[c, d],
                        translated=e,
                        shuffled=h,
                        score_of_25=score,
                    )
                else:
                    r = Random(721)
                    a = [
                        run(f, y)
                        for y in [[0] * 4, [1000, 500, 100, 0], [0, 500, 100, 1000]]
                        + [[r.randrange(1001) for i in range(9)] for _ in range(20)]
                    ]
                    if any(type(v) != int or v < 0 for v in a):
                        raise ValueError("nonnegative integers")
                    info = dict(
                        constant=a[0],
                        improving=a[1],
                        stalled=a[2],
                        diversity=len(set(a[3:])),
                    )
                    score = info["diversity"] + int(a[1] != a[2])
            except Exception as ex:
                score, info = -1, type(ex).__name__ + ":" + str(ex)[:60]
            history.append((score, s.replace("\r", "")[:450], info))
        results[kind] = history
    return results


def challenge(out, results):
    data = {}
    for k, task in [
        (
            "need",
            "Score whether to buy another observation. def need(y): return a nonnegative integer. y normalized observed costs 0 to 1000 in temporal order, 4..17 items. Goal to minimize final cost. Do not ignore time order. Explain nothing.",
        ),
        ("weight", tasks["weight"]),
    ]:
        history = []
        src = results[k][-1][1]
        for i in range(19, 24):
            try:
                f = parse(src, k)
                seq = [0, 100, 40, 30, 20, 19, 0]
                if k == "need":
                    inputs = [
                        [seq],
                        [seq[::-1]],
                        [[50] * 7],
                        [[0, 0, 50, 50, 100, 100, 100]],
                        [[100, 100, 100, 50, 50, 0, 0]],
                    ]
                    z = [run(f, *args) for args in inputs]
                    miss = [
                        (
                            inputs[a],
                            inputs[b],
                            z[a],
                            z[b],
                            "should distinguish these histories",
                        )
                        for a, b in [(0, 1), (3, 4)]
                        if z[a] == z[b]
                    ]
                else:
                    inputs = [
                        [seq, y]
                        for y in (
                            seq,
                            [100 - x for x in seq],
                            seq[2:] + seq[:2],
                            [40] * 7,
                        )
                    ]
                    z = [run(f, *args) for args in inputs]
                    miss = [
                        (inputs[a], inputs[b], z[a], z[b], "first should score higher")
                        for a, b in [(0, 2), (1, 2), (0, 3), (1, 3)]
                        if z[a] <= z[b]
                    ]
                if any(type(v) != int or v < 0 for v in z):
                    raise ValueError("nonnegative integers")
                if not miss:
                    break
                note = str(miss[:2])
            except Exception as ex:
                note = type(ex).__name__ + ":" + str(ex)[:80]
            history.append(note)
            msg = (
                task
                + "\nThis implementation failed:\n"
                + src
                + "\nActual counterexamples: "
                + note
                + "\nFailures so far: "
                + str(len(history))
                + ". Replace the algorithm. Integer arithmetic // only. One function."
            )
            src = local_request(
                out / (k + str(i) + ".json"),
                system,
                msg,
                83627 + i * 3 + (k == "weight"),
                340,
                0.23 + 0.12 * (i - 19),
            ).replace("\r", "")[:450]
        data[k] = history
    return data


def replay(folder=None):
    global archive, fresh
    fresh = folder is not None
    out = folder or HERE
    if fresh:
        out.mkdir(parents=True, exist_ok=False)
    archive = json.loads((HERE / "proposals.json").read_bytes())
    past = {k: [] for k in tasks}
    for i in range(6):
        for j, (k, task) in enumerate(tasks.items()):
            hint = (
                " "
                if k in ("weight", "point")
                else " Test cases are real receipt vector with zero extra cost, unchanged decisions with cost, stable gains exceeding cost, gains smaller than cost, unchanged free, one lucky outlier with net loss, and noisy positive gains."
            )
            msg = (
                context
                + task
                + hint
                + "\nCritically improve upon prior observations. Avoid identical code. "
                + str(past[k][-1:])
                + "\nOne function only, use integer arithmetic with //."
            )
            key = k + str(i)
            s = local_request(
                out / (key + ".json"),
                system,
                msg,
                152027 + 4 * i + j,
                310,
                0.16 + 0.11 * i,
            )
            try:
                res = grade(k, s)
            except Exception as e:
                res = type(e).__name__ + ":" + str(e)[:90]
            past[k].append([s.replace("\r", ""), res])
    new = {k: [] for k in tasks}
    hints = {
        "worth": "def worth(g,c) returns a Boolean. Prior versions mistakenly accepted zero benefit. Test [0,0] [0,0] must reject. Each g can be negative; c nonnegative in same units. Robustly compare paired realized improvement against cost; avoid blind aggregates.",
        "price": "def price(g,c) returns a signed INTEGER. Prior proposals hide losses and score the actual 47 harmful switches +51705. Preserve BOTH positive and negative values and the cost of trials with no change. If g=[0,0] and c=[2,2], the output must be negative. If g=[0,0] and c=[0,0], output zero. Make positive and negative gains comparable.",
        "weight": "Write def weight(x,y) that returns an integer association strength between two lists of integers. Examples: [1,2,3,4] with [1,2,3,4] or [4,3,2,1] must both score high; either with [3,3,3,3] score zero. Invent your statistic in integer math, under 1 billion. Length <=18. 0 to 100 for each entry.",
        "point": "Write def point(x,y,q) predicts y for a new x=q. Learn a predictive law from the paired lists of 4..18 integers. Example [1,2,3] and [3,5,7] and q=5 returns 11. [3,4,5] and [7,5,3] and q=1 returns 11. Handle constant x. Integer math; use // not /.",
    }
    for i in range(6, 10):
        for j, k in enumerate(["price", "weight", "worth", "point"]):
            msg = (
                hints[k]
                + "\n"
                + ("Last measurement " + str(new[k][-1][1]) if i > 6 else "")
                + "\nUse at most eight lines. Function only."
            )
            s = local_request(
                out / (k + str(i) + ".json"),
                system,
                msg,
                152027 + 4 * i + j,
                290,
                0.16 + 0.13 * (i - 6),
            )
            try:
                res = grade(k, s)
            except Exception as e:
                res = type(e).__name__ + ":" + str(e)[:65]
            new[k].append([s.replace("\r", ""), res])
    reference = new
    feed = {k: [] for k in tasks}
    for i in range(10, 13):
        for j, k in enumerate(["point", "weight", "worth", "price"]):
            seed = {"point": 2, "weight": 3, "price": 0, "worth": 1}[k]
            suggestion = {
                "point": "Input x=[1,2,3] y=[3,5,7] q=5 expected 11. Your mismatched positions led to wrong output. Fix the indexing and degenerate slopes, rely on corresponding observations.",
                "weight": "Uncentered size is misleading. A constant feature is useless. Negation should not affect the importance. How to measure strength?",
                "worth": "Lists g and c of equal length. Lexicographic comparison g>c accepts [99,-25,-30,-50] vs [2,2,2,2]. Reject this and allow reliable net gains.",
                "price": "Utility must be a scalar integer and preserve negative results. Exclude flat score changes.",
            }[k]
            src = reference[k][seed][0] if not feed[k] else feed[k][-1][0]
            prompt = (
                tasks[k]
                + "\n"
                + suggestion
                + "\nRepair your previous solution:\n"
                + src[:500]
                + "\nOutput one corrected function."
            )
            s = local_request(
                out / (k + str(i) + ".json"),
                system,
                prompt,
                81825 + i * 4 + j,
                310,
                0.14 + 0.18 * (i - 10),
            )
            try:
                res = grade(k, s)
            except Exception as e:
                res = type(e).__name__ + ":" + str(e)[:65]
            feed[k].append([s.replace("\r", ""), res])
    report = {k: past[k] + new[k] + feed[k] for k in tasks}
    report["extra"] = revisit(out)
    report["challenge"] = challenge(out, report["extra"])
    if fresh:
        (out / "grades.json").write_text(json.dumps(report, indent=2))
    return report


if __name__ == "__main__":
    result = replay(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
    for k in result:
        print(k, [v[1] for v in result[k]])
