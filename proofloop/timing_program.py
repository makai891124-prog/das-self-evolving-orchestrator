"""Reviewer checks a proposed reassignment without giving the generator the confirmation set."""

from pathlib import Path
import json, hashlib
from .summit.program import parse, run
from .value.lab import HERE, system


def timing(local_request, out, system, feedback):
    rows = feedback["contrasts"]
    summary = {
        k: [v["gross"], v["extra"], v["net"]]
        for k, v in rows.items()
        if k.startswith(("high-", "off-prefix"))
    }
    goal = (
        "Terminal regret is smaller when better. Signed reductions, extra observation counts and net reductions in 384 paired trials: "
        + str(summary)
        + ". At price 500 per label an adaptive rule wins against 18 calls and against a constant 17 on average. We need a placebo for whether timing itself contributes, apart from cost saving. Design def control(n): produce a list of indices of length n, to reassign measurement budgets among comparable trials without seeing results. Never keep a trial paired to itself. Preserve all budgets, one index each. n is the number of trials 2..32. Return indices 0..n-1. No random or imports. No [::-1] on range."
    )
    history = []
    for j in range(6):
        prompt = (
            goal
            + "\nPast mechanisms with tests, fix any counterexample. If they all pass, try a different mechanism. "
            + str(history[-2:])
        )
        src = local_request(
            out / ("control" + str(j) + ".json"),
            system,
            prompt,
            75104 + j,
            300,
            0.18 + 0.115 * j,
        ).replace("\r", "")
        try:
            fn = parse(src, "control")
            for n in range(2, 33):
                p = run(fn, n)
                if not (
                    type(p) == list
                    and all(type(v) == int for v in p)
                    and sorted(p) == list(range(n))
                    and all(i != v for i, v in enumerate(p))
                ):
                    raise ValueError(
                        "not a derangement at n=" + str(n) + " got " + str(p)[:70]
                    )
            outcome = "pass"
        except Exception as ex:
            outcome = type(ex).__name__ + ":" + str(ex)[:120]
        history.append((src, outcome))
    return history


def control():
    path = HERE / "timing.json"
    archive = json.loads(path.read_bytes())

    def reader(p, system, prompt, seed, cap, temperature):
        obj = dict(
            system=system, prompt=prompt, seed=seed, cap=cap, temperature=temperature
        )
        item = archive[p.stem]
        if (
            hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()
            != item["digest"]
        ):
            raise ValueError("prompt changed")
        return item["text"]

    history = timing(
        reader, HERE, system, json.loads((HERE / "transfer.json").read_bytes())
    )
    j = next(i for i, (_, z) in enumerate(history) if z == "pass")
    return j, parse(history[j][0], "control")
