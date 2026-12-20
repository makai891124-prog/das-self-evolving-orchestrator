"""Replay all model prompts from observations and preceding replies. No network calls.
An optional local backend can collect a separate run; captured programs are never executed natively.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys
from proofloop.observer.induction import get
from proofloop.field.heldout import read
from proofloop.summit.program import parse, run
from proofloop.observer.transfer import forecast


def lab(folder, live=None):
    archive = read("requests.json")
    raw = get("programs.json")
    meta = read("attempts.json")
    previous = {}
    out = folder.parent

    def local_request(path, system, prompt, seed, cap, temp):
        name = path.name
        if live is not None:
            from orchestrator.adapt_history import local_request as local

            text = local(live / name, system, prompt, seed, cap, temp)
        else:
            req = dict(
                system=system, prompt=prompt, seed=seed, cap=cap, temperature=temp
            )
            if (
                sha256(json.dumps(req, sort_keys=True).encode()).hexdigest()
                != archive[name][1]
            ):
                raise ValueError("different feedback at " + name)
            key = path.stem
            text = (meta[key[4:]] if key.startswith("meta") else raw[key[3:]]).replace(
                "\n", "\r\n"
            )
        previous[name] = text
        return text

    import statistics, ast

    data = get("pairs.json")

    def payoff(r):
        a, x, b, y, c = r
        return (b - a) * 100 + int(20 * (x - y) / c)

    history = [payoff(r) for r in data]
    cases = [(history[i - 12 : i], history[i]) for i in range(12, 2100)]
    idx = [i for i, (_, y) in enumerate(cases) if abs(y) >= 100]
    sample = (
        [cases[i] for i in idx if cases[i][1] < 0][:8]
        + [cases[i] for i in idx if cases[i][1] > 0][:8]
        + cases[0:12]
    )
    ctx = (
        "Experience streams. Equal budget action B has a new heuristic, A an old one. x contains the last 12 signed advantages B over A (integer, oldest first); +/-100 signal decisive outcome changes, smaller magnitudes costs. Predict next signed advantage. Reuse, repair or retire histories. Examples (x,next): "
        + str(sample)
    )
    sys0 = "Design executable mathematical instruments yourself. Return ONE function, no prose. Pure restricted Python integer arithmetic + - * // %, comparisons, if, lists, for loops, sum min max abs range len sorted set enumerate zip int only. No imports, floats, powers, lambdas, strings, comments outside the function or recursion. Results must fit signed 9 digits. Handle ties and zero."
    feedback = ""

    def score(f):
        vals = [run(f, x) for x, y in cases]
        if not all(type(v) in (int, bool) for v in vals):
            raise ValueError("non integer")

        def pair(i):
            return sum((a > b) - (a < b) for a in [vals[i]] for b in vals[::7]) / len(
                vals[::7]
            )

        return dict(
            distinct=len(set(vals)),
            negative_rank=round(
                statistics.mean(pair(i) for i in idx if cases[i][1] < 0), 3
            ),
            positive_rank=round(
                statistics.mean(pair(i) for i in idx if cases[i][1] > 0), 3
            ),
        )

    for gen in range(4):
        for k in range(3):
            task = (
                "Invent a new scalar dimension def feature(x): that separates impending failures of B from gains. Choose your own structural representation. Do not return a prediction label. Maximize rank separation."
                if k < 2
                else "Design an acceptance test def accept(x): for a newly learned memory rule. x is a variable length list of signed improvements vs incumbent in consecutive validation blocks. Accept stable evidence, reject deceptive gains. Return a boolean."
            )
            prompt = (
                ctx
                + "\nPast instrument results on development cases only; autonomously diagnose, avoid duplicates, improve them. "
                + feedback[-1850:]
                + "\n"
                + task
            )
            name = "accept" if k == 2 else "feature"
            source = local_request(
                out / f"gen{gen}_{k}.json",
                sys0,
                prompt,
                13131 + gen * 3 + k,
                420,
                0.28 + 0.14 * k,
            )
            try:
                f = parse(source, name)
                res = (
                    score(f)
                    if k < 2
                    else [
                        run(f, x)
                        for x in [
                            [2] * 6,
                            [-2] * 6,
                            [0] * 6,
                            [-3] * 5 + [20],
                            [2, -2, 2, -2, 2, -2],
                        ]
                    ]
                )
            except Exception as e:
                res = type(e).__name__ + str(e)[:70]
            feedback += f"\n{source[:405]} -> {res}"
    feedback = ""
    probes = [
        [2] * 6,
        [-2] * 6,
        [0] * 6,
        [-3] * 5 + [20],
        [2, -2, 2, -2, 2, -2],
        [5, 2, 4, -1, 2, 1],
        [0, 0, 0, 0, 0, 100],
    ]
    labels = [True, False, False, False, False, True, False]
    seen = set()
    for gen in range(4, 8):
        for k in [0, 2, 1]:
            task = [
                "Discover an order sensitive numeric feature(x) for rank separation of next gain vs next loss in the streams above. So far mean and magnitude collapse rearrangements. Produce a distinct construction; no division except //.",
                "Discover a numeric feature(x) to resolve structural collisions on sequences of 1 to 100 nonnegative token widths of anonymized formal statements. Repeated statements, renamings should agree. No access to tokens, only widths. Keep the full sequence, variable length. Design a distinctive mathematical representation.",
                "Design a boolean accept(x) to validate candidate policies on a series of signed block improvements. Previous proposals rejected everything or accepted negative. Counterexamples (x,desired) "
                + str(list(zip(probes, labels)))
                + " Propose general rule that handles arbitrary magnitudes, no table memorization.",
            ][k]
            name = ["feature", "feature", "accept"][k]
            prompt = (
                (ctx if k == 0 else "")
                + "\nPrior feedback: "
                + feedback[-1220:]
                + "\n"
                + task
                + " Return one function def "
                + name
                + "(x): (NO **, NO /, max 8 lines)."
            )
            source = local_request(
                out / f"gen{gen}_{k}.json",
                sys0,
                prompt,
                13131 + gen * 3 + k,
                300,
                0.26 + 0.08 * gen,
            )
            try:
                f = parse(source, name)
                if k == 0:
                    res = score(f)
                if k == 1:
                    res = [
                        run(f, x)
                        for x in [[1], [4, 3, 2], [2, 3, 4], [1, 1, 1, 1], [1, 2] * 6]
                    ]
                if k == 2:
                    res = [run(f, x) for x in probes]
            except Exception as e:
                res = type(e).__name__ + str(e)[:70]
            feedback += f"\n{source[:345]} -> {res}"
    bad = ""
    order = ""
    for gen in range(8, 12):
        for k in [2, 0]:
            name = "accept" if k == 2 else "feature"
            if k == 2:
                task = (
                    "Design def accept(x): boolean to validate a memory policy with signed integer improvements in consecutive blocks. Infer a general rule consistent with these examples, reject unstable evidence: "
                    + str(list(zip(probes, labels)))
                    + ". Earlier attempts failed: "
                    + bad[-520:]
                )
            else:
                task = (
                    "Invent def feature(x): a single INTEGER positional statistic of a time sequence x. If you ignore temporal order the instrument is useless. For instance [2, -1, 0] and [0, -1, 2] must score differently. Be original. Handle sequences of arbitrary positive length. Previous attempts: "
                    + order[-545:]
                )
            prompt = (
                task
                + "\nReturn one concise function only. No **, no /, no statistics library, no external dependency."
            )
            source = local_request(
                out / f"gen{gen}_{k}.json",
                sys0,
                prompt,
                13131 + gen * 3 + k,
                265,
                0.12 + (0.17 * (gen - 8)),
            )
            try:
                f = parse(source, name)
                if k == 0:
                    res = score(f)
                    res["oriented"] = run(f, [2, -1, 0]) != run(f, [0, -1, 2])
                if k == 2:
                    res = [(x, t) for x, t in zip(probes, labels) if run(f, x) != t]
            except Exception as e:
                res = type(e).__name__ + str(e)[:70]
            if k == 2:
                bad += f"\n{source[:275]} wrong on {res}"
            else:
                order += f"\n{source[:260]} -> {res}"
    streams = [
        [
            [round(v * 1000) for v in losses]
            for _, losses, _ in forecast((folder / (key + ".csv")).read_bytes(), key)
        ]
        for key in ("sunspots", "co2", "macrodata")
    ]
    sys0 = "You independently design and implement a diagnostic algorithm. Plain Python function ONLY. Allowed: lists, integer + - * // %, min max sum len sorted range abs all any enumerate zip, loops and if. No ** or /, no floats, imports, lambdas, recursion, strings or keyword arguments. Avoid large values."
    gatecases = [
        ([[10, 8, 9], [9, 7, 8], [5, 8, 2]], False),
        ([[2, 3], [4, 1], [1, 1]], True),
        ([[2, 1], [2, 1], [1, 1]], False),
        ([[5, 5], [8, 9], [0, 1]], True),
        ([[1, 1], [3, 3], [3, 3]], False),
        ([[7, 7], [4, 4], [5, 5]], False),
    ]

    def grade(f):
        loss = []
        for z in streams:
            tot = 0
            for i, actual in enumerate(z[:360]):
                a = run(f, z[max(0, i - 24) : i])
                if type(a) != int or a < 0 or a >= 3:
                    raise ValueError("bad output")
                tot += actual[a]
            base = [sum(row[j] for row in z[:360]) for j in range(3)]
            loss.append([tot, base])
        return loss

    last = {0: "", 1: ""}
    for gen in range(6):
        for k in (0, 1):
            name = "choose" if k == 0 else "approve"
            task = (
                "Write def choose(x) returning integer 0,1,2 to pick tool for NEXT observation. x is 0 to 24 rows of past losses oldest first; row = [cost of tool0, cost of tool1, cost of tool2] lower is better. No other data. Earlier signed comparison missed a better tool. Cost sums for three historical environments [our router, other static tools] = [[50916,[55875,50806,112228]],[8787,[8746,11515,15053]],[99249,[130279,98761,295121]]]. Discover a new transfer strategy yourself. Tool order may change. You must handle empty history."
                if k == 0
                else "Write def approve(x) boolean to keep or reject research candidate. Rows of x each give a system's losses in different periods, all integers. The FINAL row is the candidate. Previously the wrong promotion happened on [[8746],[11515],[15053],[8787]]. Infer the intended general rule over any number of rows and periods. Example evidence "
                + str(gatecases)
            )
            prompt = (
                task
                + "\nLearn from feedback; redesign your own math if needed. "
                + last[k][-1300:]
                + "\nReturn the function only. 10 lines maximum."
            )
            src = local_request(
                out / f"meta{gen}_{k}.json",
                sys0,
                prompt,
                17240 + gen * 3 + k,
                285,
                0.19 + 0.09 * gen,
            )
            try:
                f = parse(src, name)
                res = (
                    grade(f)
                    if k == 0
                    else [(x, t) for x, t in gatecases if run(f, x) is not t]
                )
            except Exception as e:
                res = type(e).__name__ + str(e)[:74]
            last[k] += (
                f"\n{src[:455]} -> "
                + ("your total then static totals: " if k == 0 else "wrong on: ")
                + str(res)
            )
    last = {0: "", 1: ""}
    for gen in range(6, 10):
        for k in (0, 1):
            name = "choose" if k == 0 else "approve"
            task = (
                "Write def choose(x) returning integer 0,1,2 to pick tool for NEXT observation. x is 0 to 24 rows of past losses oldest first; row = [cost of tool0, cost of tool1, cost of tool2] lower is better. No other data. Earlier signed comparison missed a better tool. Cost sums for three historical environments [our router, other static tools] = [[50916,[55875,50806,112228]],[8787,[8746,11515,15053]],[99249,[130279,98761,295121]]]. Discover a new transfer strategy yourself. Tool order may change. You must handle empty history."
                if k == 0
                else "Write def approve(x) boolean to keep or reject research candidate. Rows of x each give a system's losses in different periods, all integers. The FINAL row is the candidate. Previously the wrong promotion happened on [[8746],[11515],[15053],[8787]]. Infer the intended general rule over any number of rows and periods. Example evidence "
                + str(gatecases)
            )
            task = (
                "Design def choose(x): select ONE out of three columns 0,1,2 with low anticipated future cost. x is a table of 0..24 rows (time ordered past integer costs, 3 columns). Allowed: row[i] indexing and for loops, integer arithmetic. Previous 6 rounds were rejected. Starred arguments like zip(*x) are INVALID on this machine. Empty table must return 0. Do NOT use zip or any variable argument list."
                if k == 0
                else "Infer a robust general Boolean predicate def approve(x): compare the last tool against ALL others. Each row of x contains one tool's losses across multiple periods. MINIMIZE total loss. Counterexamples (x, expected) "
                + str(gatecases)
                + " Repeating the last program is disallowed. Empty arguments are never passed."
            )
            prompt = (
                task
                + "\nLearn from feedback; redesign your own math if needed. "
                + last[k][-1300:]
                + "\nReturn the function only. 10 lines maximum."
            )
            src = local_request(
                out / f"meta{gen}_{k}.json",
                sys0,
                prompt,
                17240 + gen * 3 + k,
                285,
                0.15 + 0.17 * (gen - 6),
            )
            try:
                f = parse(src, name)
                res = (
                    grade(f)
                    if k == 0
                    else [(x, t) for x, t in gatecases if run(f, x) is not t]
                )
            except Exception as e:
                res = type(e).__name__ + str(e)[:74]
            last[k] += (
                f"\n{src[:455]} -> "
                + ("your total then static totals: " if k == 0 else "wrong on: ")
                + str(res)
            )
    last = {0: "", 1: ""}
    gatecases = [(x, sum(x[-1]) < min(map(sum, x[:-1]))) for x, _ in gatecases]
    for gen in range(10, 13):
        for k in (0, 1):
            name = "choose" if k == 0 else "approve"
            source = previous[f"meta{gen - 1}_{k}.json"].replace("\r", "")
            task = (
                "Select 1 of three columns by lowest forecast cost from matrix x of past integer losses. Each integer is at most 10000000. 0 to 24 rows of 3. Empty input return 0. Machine accepts only bounded integers up to 1000000000, NO float, NO infinity. Your previous compilation failed with float('inf') unsupported. Repair."
                if k == 0
                else "Fix Boolean approve(x). Intended to minimize total loss. Compare FINAL row with ALL others. Return False for ties. Your program failed independent checks. Human label error fixed by recount. Expected "
                + str(gatecases)
            )
            prompt = (
                task
                + "\nPrevious function to fix:\n"
                + source
                + "\n"
                + last[k][-420:]
                + "\nReturn a single corrected Python function."
            )
            src = local_request(
                out / f"meta{gen}_{k}.json", sys0, prompt, 17240 + gen * 3 + k, 290, 0.2
            )
            try:
                f = parse(src, name)
                res = (
                    grade(f)
                    if k == 0
                    else [(x, t) for x, t in gatecases if run(f, x) is not t]
                )
            except Exception as e:
                res = type(e).__name__ + str(e)[:74]
            last[k] = str(res)
    if set(previous) != set(archive):
        raise ValueError("incomplete run")
    print("programs and feedback", len(previous))


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    live = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    if live is not None:
        live.mkdir(parents=True, exist_ok=False)
    lab(folder, live)
