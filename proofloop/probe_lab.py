"""Rebuild the exact model requests from counterexamples. No native execution of generated code."""

import re
import sys
from pathlib import Path
import json
import random
from hashlib import sha256
from .probe.arena import get, report, parse, run
from .reobserve.adaptive import load


def replay(capture=None):
    out = Path(".")
    if capture is not None:
        capture.mkdir(parents=True, exist_ok=False)
    fresh = {}
    programs = get("programs")
    requests = get("receipts")
    more = load("evolve")
    actual = {}

    def get_source(name, payload):
        k, g = re.fullmatch("([a-z]+)([0-9]+)", name.stem).groups()
        key = k + "." + g
        if key in actual:
            raise ValueError("duplicate")
        digest = sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()
        actual[key] = digest
        if key in requests:
            if digest != requests[key]["sha"]:
                raise ValueError("prompt drift " + key)
            return programs[key]
        if digest != load("requests")[key]:
            raise ValueError("later prompt drift " + key)
        return more[k][int(g)][0]

    def local_request(name, system, prompt, seed, cap, temp):
        if capture is not None:
            from orchestrator.adapt_history import local_request as request

            s = request(capture / name.name, system, prompt, seed, cap, temp)
            tag, i = re.fullmatch("([a-z]+)([0-9]+)", name.stem).groups()
            fresh[tag + "." + i] = s.replace("\r", "")
            return fresh[tag + "." + i]
        return get_source(
            name,
            dict(system=system, prompt=prompt, seed=seed, cap=cap, temperature=temp),
        )

    def reason(name, prompt, seed):
        if capture is not None:
            # A separate single-model run, with no dependency on a second GGUF.
            return local_request(name, system, prompt, seed, 300, 0.54)
        return get_source(name, dict(system="", prompt=prompt, backend="reasoner"))

    system = "You are the local experiment designer. Return only a concise executable Python function without markdown, imports or commentary. Restricted evaluator: integer literals only (abs <= 1000000000), + - * // %, comparisons, list indexing, list comprehensions, simple for loops, if, sum min max abs len sorted set range enumerate zip reversed all any int. No /, **, slices, kwargs, strings, lambda, starred args or external names. Keep below 10 lines."
    tasks = {
        "query": """An experience index has 7 conflicting pairs. Four pairs have no stored statements; three others have the same anonymized shapes. Decide what to read to distinguish a defect in the observation from a change of episode, preserving mathematical identity. Available raw record fields in an unordered bag. Return one function def inspect(s, p): computing a short tuple of observations using any of them. s is an exact statement as a list of UTF8 bytes after removing declaration names, empty when absent. p is a list of bytes recording the pre-attempt execution configuration. Do not treat new configuration as a new theorem. Avoid raw data dumps. Previous code masked all operation names. Conflicting example: grab n (pairUp xs ys) versus omitN n (pairUp xs ys).""",
        "score": """Last experiment on many hidden minima: gradient 77 wins, random probes 274, distant probes 317, history-guided 184, joint 235 of 512. Invent which new observation to compute from RAW causal trace to guide the next query and avoid old bad advice. Write def score(d,y): returning one integer utility, HIGHER queried first. d is a list of distances from this particular candidate to each previously evaluated location (0..1000), y list of their measured losses (0..1000, lower better), in time order, same length 1..30. You choose how to observe interactions, and whether to reuse, correct or ignore old evidence. Handle equal values. No arbitrary external input.""",
        "intervene": """The archive of old low losses appears to hurt exploration. Design a counterfactual experiment to test if a scoring policy depends on the historical evidence about location. Write def intervene(x): accepting the chronological list of integer historical losses. Return a NEW list of same length and multiset, change their association with old locations to probe what matters. Handle ties. Do not mutate x.""",
        "prefer": """Design your own falsifiable criterion def prefer(a,b): for accepting a new experimental method, boolean. a and b are paired independent test loss lists (integer, nonempty, same length 1 to 100), a proposed, b incumbent, lower is better. Reject false progress, allow strong reliable progress. Do not rely on a fixed choice of units or case ordering. Choose your notion of evidence.""",
    }

    previous = {k: [] for k in tasks}
    for g in range(7):
        for k, task in tasks.items():
            if g == 0:
                src = local_request(
                    out / (k + "0.json"),
                    system,
                    task,
                    14130 + list(tasks).index(k),
                    360,
                    0.24,
                )
            else:
                notes = {
                    "score": "You can autonomously request additional raw arrays by adding h or q to your function signature: h is a list of previous coordinate lists, q the candidate coordinate list. All coordinates 0..1000. Invent a NEW score, higher wins. Your own total terminal loss should be LOW. Do not assume how many dimensions.",
                    "query": "The operation name may change without changing length, or variable names change. Your observer should separate operator from configuration. Probe words include grab and drop.",
                    "intervene": "Keep all entries with exact counts. No slice syntax allowed. Produce a different arrangement.",
                    "prefer": "A single massive improvement may hide many regressions. Investigate stability. Lower losses are better.",
                }
                prompt = (
                    task
                    + "\n"
                    + notes[k]
                    + "\nReceipts and old programs, never repeat a failed one:\n"
                    + str(previous[k][-2:])
                    + "\nUse NEW code with simple arithmetic only. No list slicing or imports."
                )
                src = local_request(
                    out / (k + str(g) + ".json"),
                    system,
                    prompt,
                    14130 + 10 * g + list(tasks).index(k),
                    290,
                    0.20 + 0.09 * g,
                )
            try:
                res = report(k, src)
            except Exception as e:
                res = type(e).__name__ + ":" + str(e)[:65]
            previous[k].append([src.replace("\r", "")[:470], res])
    tips = {
        "query": "Compare raw byte lists of names even of equal length; a renaming of variables at the end should not matter. Separate fields. Empty must work. Output numerical tuple.",
        "score": "Different candidate points have different d but the SAME y. Merely adding terms depending only on y cancels! Build an interaction. Probe novel ideas.",
        "intervene": "Implement a permutation. You must preserve every count even if x=[1,1,1,0].",
        "prefer": "Refuse isolated gains when almost all cases become worse. Consider [0,9,9,9] versus [100,1,1,1].",
    }

    for gen in range(7, 11):
        for i, k in enumerate(["intervene", "score", "prefer", "query"]):
            name = out / (k + str(gen) + ".json")
            prompt = tasks[k] + "\n" + tips[k]
            if gen >= 8:
                prompt += (
                    "\nLast automatic measurement: "
                    + str(previous[k][-1][1])
                    + ". Solve independently. Never return comments or explanation. Invent a short function."
                )
            if gen == 7:
                src = reason(name, prompt, 31025 + i)
            else:
                src = local_request(
                    name,
                    system,
                    prompt,
                    14130 + 10 * gen + i,
                    285,
                    0.12 + 0.18 * (gen - 8),
                )
            try:
                res = report(k, src)
            except Exception as e:
                res = type(e).__name__ + ":" + str(e)[:60]
            previous[k].append([src.replace("\r", "")[:470], res])
    brief = {
        "indices": "Write def indices(n) returning list of all integer positions 0..n-1 in a NEW order, no repeats. This is a counterfactual to break chronological association without losing any sample. n>=1. Invent the order. No slicing.",
        "query": "def inspect(s,p): choose a tuple of 2 integers from two nonempty lists of byte values OR empty lists. First component must discriminate [103,114,97,98,32,110] from [100,114,111,112,32,110], identify the initial word. Second should discriminate use of two configurations even if same length. len cannot distinguish either. Character 32 separates words. Invent the simplest useful observation independently.",
        "prefer": "Write def prefer(a,b) returns Boolean to choose candidate list of losses a over incumbent b on paired trials. Low loss is good. Examples desired True for ([1,2,0],[9,8,5]), False for ([0,9,9,9],[100,1,1,1]), False for ([2,2],[2,2]), False for ([8,8],[1,1]). Invent a robust criterion. The mean can be fooled. Must apply to any list length.",
        "score": "def score(d,y) to predict the utility of querying one location; larger score should mean more attractive. d[i] is distance to point i and y[i] is loss at point i (0<=d[i],y[i]<=1000). Invent a new mathematical rule to give higher scores to points NEAR LOW LOSSES and FAR FROM HIGH LOSSES. Candidate rank must change if y is permuted. Both arrays length 4 to 25. Use integer arithmetic. No powers. Do not use min of a potentially empty list.",
    }
    data = {k: [] for k in brief}
    for j in range(4):
        for i, k in enumerate(brief):
            g = 11 + j
            msg = (
                brief[k]
                + "\n"
                + ("Failed observations " + str(data[k][-1][1]) if j else "")
                + "\nReturn only the function, no explanation."
            )
            s = local_request(
                out / f"{k}{g}.json",
                system,
                msg,
                243140 + j * 5 + i,
                225,
                0.15 + 0.14 * j,
            )
            try:
                if k == "indices":
                    f = parse(s, k)
                    res = sum(
                        sorted(run(f, t)) == list(range(t))
                        and run(f, t) != list(range(t))
                        for t in range(4, 26)
                    )
                else:
                    res = report(k, s)
            except Exception as e:
                res = type(e).__name__ + ":" + str(e)[:50]
            data[k].append([s, res])
    if capture is not None:
        from .probe.learn import train

        (capture / "programs.json").write_text(json.dumps(fresh, indent=2))
        try:
            result = dict(draft=train(fresh), promoted=False)
        except (
            ValueError,
            KeyError,
            IndexError,
            ArithmeticError,
            TypeError,
            SyntaxError,
        ) as exc:
            result = dict(rejected=type(exc).__name__, promoted=False)
        (capture / "training.json").write_text(json.dumps(result, indent=2))
        print(
            "completed separate development run",
            len(fresh),
            "automatic promotion disabled",
        )
        return
    a = get("blind")
    names = list(next(iter(a["batches"].values()))["metrics"])
    records = {
        k: [z["metrics"][k]["total"] for z in a["batches"].values()] for k in names
    }

    def measure(src):
        f = parse(src, "sense")
        vals = []
        # Allow the program to request a subset of unnamed raw instrument fields.
        for n in [4, 8]:
            for ncols in [1, 2, 4, 6, 9, 11]:
                rng = random.Random(5430 + n + ncols)
                h = [[rng.randint(0, 1000) for i in range(ncols)] for j in range(n)]
                y = [rng.randint(0, 1000) for j in range(n)]
                for loss in [y, y[::-1], [0] * n]:
                    raw = dict(y=loss, h=h)
                    v = run(f, *(raw[x.arg] for x in f.args.args))
                    if type(v) != int:
                        raise ValueError("integer")
                    vals.append(v)
        return dict(
            distinct=len(set(vals)),
            responsive=sum(vals[i] != vals[i + 1] for i in range(0, len(vals), 3)),
        )

    def judge(src):
        f = parse(src, "retire")

        def ok(x, y):
            s = run(f, x, y)
            if type(s) != bool:
                raise ValueError("boolean")
            return s

        fixtures = [
            ([4] * 4, [1] * 4, True),
            ([1] * 4, [1] * 4, False),
            ([1, 1, 0, 0], [2] * 4, False),
        ]
        failed = sum(ok(x, y) != z for x, y, z in fixtures)
        return dict(
            contradictions=failed,
            retired=[k for k, v in records.items() if ok(v, records["both"])],
        )

    prompts = {
        "sense": "Design the first layer of a new sensor from scratch for transfer across tables of different dimensions. Name your own requested raw fields as arguments of a Python function sense. Available h a matrix of previous query coordinates (4 or 8 rows, 1 to 15 columns, each 0..1000), y a list of corresponding losses (0..1000, possibly tied). You may select one or both inputs by name. Return a scalar integer observation of useful structure predicting when remote or local sampling, saved experience, or model prediction will work better. No candidate-specific information. Use a new concept, avoid mere list length.",
        "retire": "Autonomously design def retire(a,b). a = total losses of a particular strategy in independent environments, b = losses of a reference. Return a boolean to retire an experience when it no longer transfers; smaller losses are better, avoid reacting to one atypical regression.",
    }
    history = {k: [] for k in prompts}
    for j in range(5):
        for i, (k, task) in enumerate(prompts.items()):
            note = (
                "Previous learned choice all lost to no_intervention in all four. Total losses by tool across four domains: "
                + str(records)
                + "\n"
            )
            prompt = (
                note
                + task
                + "\nPrevious candidates and tests: "
                + str(history[k][-1:])
                + "\nAvoid duplicates and invalid Python. Only integer arithmetic. At most six lines."
            )
            src = local_request(
                out / f"{k}{j}.json",
                system,
                prompt,
                71012 + j * 2 + i,
                270,
                0.23 + 0.14 * j,
            )
            try:
                ver = (measure if k == "sense" else judge)(src)
            except Exception as e:
                ver = type(e).__name__ + str(e)[:65]
            history[k].append([src.replace("\r", ""), ver])
    if history != more or len(actual) != 70:
        raise ValueError("incomplete replay")
    print("replayed 70 requests including abstentions")


if __name__ == "__main__":
    replay(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
