"""Diagnostic only. Audit each observed first-batch outcome against all immediate splits."""

from .hidden_option import *
from collections import defaultdict
from statistics import mean


def contrasts(rows):
    result = []
    for a in range(5):
        diff = [r[a + 1] - r[0] for r in rows]
        result.append(
            dict(
                early=[a, 4 - a],
                gain=round(mean(diff), 8),
                wins=sum(x > 0 for x in diff),
                harm=sum(x < 0 for x in diff),
            )
        )
    return dict(n=len(rows), remaining=result)


def examine(dims):
    # Post-hoc withdrawal, hidden proposals. Re-run each continuation from
    # the same 12+2 actual purchases and verify the logged decisions.
    p = read(DIR / "redacted.json")["True"]["primary"]
    groups = defaultdict(list)
    all_cases = []
    previous = read(DIR / "hidden_result.json")[str((True, dims))]["summary"]
    for f, design, r, idx in stream(True, range(6, 16), dims):
        raw, arms, c = case(f, design, r)
        x, y = [scaled(raw, min(min(raw), f(q[0]))) for q in arms]
        if f.state.evaluations != 14:
            raise ValueError("prefix")
        prefix = key(features(c, [0, x], [0, y]), p["axes"])
        later, plan = run(f, design, r, p)
        if plan[0] != [1, 1]:
            raise ValueError("different initial purchase")
        row = [later]
        for a in range(5):
            early, _ = run(f, design, r, None, forced=[[1, 1], [a, 4 - a]])
            row.append(early)
        groups[prefix].append(row)
        all_cases.append(row)
    if round(mean(t[0] for t in all_cases), 7) != previous["mean"]["option"]:
        raise ValueError("option drift")
    if round(mean(t[2] for t in all_cases), 7) != previous["mean"]["fixed"]:
        raise ValueError("baseline drift")
    return dict(
        all=contrasts(all_cases),
        states={k: contrasts(v) for k, v in sorted(groups.items())},
    )


if __name__ == "__main__":
    if read(DIR / "hidden_lock.json") != seal_hidden():
        raise ValueError("drift")
    result = {str(dims): examine(dims) for dims in (DIMS, (3, 20))}
    put(Path(__file__).with_suffix(".json"), result)
    for k, v in result.items():
        print(k, v["states"]["4161"])
