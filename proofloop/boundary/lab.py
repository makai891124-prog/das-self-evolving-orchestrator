"""Feedback from real failures and counterexamples. No eval or generated imports."""

import sys, json, hashlib
from pathlib import Path
from random import Random
from ..summit.program import parse, run
from .ledger import HERE, read, put

SYSTEM = "One Python function only. Use integer operations + - * // %, if, comparisons, list comprehensions, indexing, slices, sum min max abs len sorted zip range enumerate list set int any all. NO imports, recursion, lambda, floats, /, **, keywords, strings, or markdown. Maximum 8 lines. All values smaller than 1 billion."
TASKS = {
    "null": "Write def null(y): design a falsification test for a history of observations. Input y is a list of 12 to 17 observed integer losses. Return a list containing exactly the same values with identical counts, but largely break their association to the input order. No randomness.",
    "mass": "Write def mass(y): assign integer importance to each past observation for steering future choices. y is a list of losses 0..100 with length 12..17. Smaller loss is more promising. Return a list of nonnegative integer weights, same length. Give useful weight to better samples without letting one lucky minimum dominate.",
    "cue": "Write def cue(y): invent a scalar integer observable to tell when the recent part of a history of 12 paid losses suggests trust in the current search procedure. Smaller loss is better. History is normalized 0..100. Distinguish recent improvement, plateaus or failures. Choose a statistic.",
    "check": "Write def check(y,p): invent an integer diagnostic for when a spatial neighbor mechanism is reliable. y is a list of 12 actual ordered losses and p is a list of their 12 leave-one-out spatial estimates. All inputs are integer 0 to 100. Detect whether predictions are informative.",
    "policy": "Write def policy(y,d): design a rule for when to correct a history-based attraction field. y is a list of 12 losses from 0 to 100 and d is a list of 12 integer distances 0 to 100 from each point to its closest other observed point. Return one integer evidence statistic. Detect spatial isolation of useful observations or other failures.",
}


def cases():
    r = Random(715302)
    for n in range(12, 18):
        for v in [
            [0] * n,
            list(range(n)),
            [90] * (n - 1) + [0],
            [r.randrange(101) for _ in range(n)],
            [0, 1, 2] * (n // 3) + [70] * (n % 3),
        ]:
            yield v


def grade(k, code):
    f = parse(code, k)
    rng = Random(1835)
    values = []
    hits = 0
    for y in cases():
        u = list(y)
        rng.shuffle(u)
        z = run(f, y, u) if k in ("check", "policy") else run(f, y)
        if k in ("null", "mass"):
            if type(z) != list or len(y) != len(z) or any(type(v) != int for v in z):
                raise ValueError("one integer per observation")
            if k == "null":
                if sorted(y) != sorted(z):
                    raise ValueError("changed multiset " + str(y)[:60])
                hits += sum(a != b for a, b in zip(z, y))
            else:
                if min(z) < 0 or sum(z) == 0 or max(z) > 1000000:
                    raise ValueError("invalid mass on " + str(y)[:65])
                if len(set(y)) > 1:
                    hits += int(
                        z[y.index(min(y))] > z[y.index(max(y))] and 2 * max(z) <= sum(z)
                    )
        else:
            if type(z) != int:
                raise ValueError("scalar integer expected")
            values.append(z)
            if k == "check":
                hits += int(run(f, y, y) != z)
            elif k == "policy":
                hits += int(run(f, y, u[::-1]) != z)
            else:
                hits += int(run(f, y[::-1]) != z)
    return hits + len(set(values)), dict(distinct=len(set(values)), sensitivity=hits)


def lab(new=None):
    if new:
        from orchestrator.adapt_history import local_request

        new.mkdir(parents=True, exist_ok=True)
    archive = {} if new else read(HERE / "proposals.json")
    history = {k: [] for k in TASKS}
    ledger = read(HERE / "ledger.json")
    for i in range(6):
        for j, (k, goal) in enumerate(TASKS.items()):
            past = history[k]
            context = (
                "Two batches show signed gains against reversing the budget, equal allocation and switching to a neighbor after 12 probes: "
                + str(ledger)
                + ". Zero continuations are unexposed.\n"
                if i in (0, 3)
                else ""
            )
            hint = ""
            if past and i % 3:
                best = max(past, key=lambda t: t[0])
                hint = (
                    "\nLast test: "
                    + str(past[-1][1])
                    + ". Best attempt: "
                    + best[2][:300]
                    + "\nIf failing, fix the error. If successful, invent a different mechanism to test."
                )
            prompt = (
                context
                + goal
                + hint
                + "\nOnly the function. Use integer // for division."
            )
            key = k + str(i)
            params = dict(
                system=SYSTEM,
                prompt=prompt,
                seed=170381 + 5 * i + j,
                cap=265,
                temperature=0.17 + 0.115 * i,
            )
            digest = hashlib.sha256(
                json.dumps(params, sort_keys=True).encode()
            ).hexdigest()
            if new:
                p = new / (key + ".json")
                s = local_request(
                    p, SYSTEM, prompt, params["seed"], 265, params["temperature"]
                ).replace("\r", "")
                archive[key] = dict(text=s, utc=read(p)["utc"], digest=digest)
            if archive[key]["digest"] != digest:
                raise ValueError("feedback drift " + key)
            s = archive[key]["text"]
            try:
                score, res = grade(k, s)
            except Exception as exc:
                score, res = -1, type(exc).__name__ + ":" + str(exc)[:90]
            past.append([score, res, s])
            if new:
                print(key, score, flush=True)
                (new / "progress.json").write_text(json.dumps(history))
    if new:
        put(new / "proposals.json", archive)
    return history


if __name__ == "__main__":
    result = lab(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
    print({k: [a[0] for a in v] for k, v in result.items()})
