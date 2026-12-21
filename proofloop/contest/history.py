"""Reachability and empirical falsification without a named split baseline."""

from ..hidden_option import (
    DIR,
    read,
    put,
    seal_hidden,
    case,
    run,
    stream,
    scaled,
    key,
    features,
    Path,
    sys,
    product,
    log1p,
)
from ..option.blind import policies, request, sha256
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from statistics import mean
import json

BASE = Path(__file__).resolve().parent
D = (3, 20)


def readout(f, design, rev):
    raw, arms, c = case(f, design, rev)
    pre, _, _ = design
    first = [f(arm[0]) for arm in arms]
    paid = [scaled(raw, min(min(raw), x)) for x in first]
    rows = sorted(zip(raw + first, pre + [arm[0] for arm in arms]), key=lambda z: z[0])
    return arms, paid, c, rows


def reachable(actions, n):
    # Infer the primitive increments from logged actions. Execute only states
    # conserving total budget. Keep a single witness for each purchase vector.
    axes = sorted(
        set(
            tuple(int(i == j) for i in range(len(r)))
            for r in actions
            for j, v in enumerate(r)
            if v > 0
        )
    )
    initial = (0,) * len(axes[0])
    front = {initial: ()}
    for _ in range(n):
        new = {}
        for state, words in front.items():
            for a in axes:
                nxt = tuple(i + j for i, j in zip(state, a))
                new.setdefault(nxt, words + (a,))
        front = new
    return front


def collect():
    if seal_hidden() != read(DIR / "hidden_lock.json"):
        raise ValueError("antecedent")
    p = read(DIR / "redacted.json")["True"]["primary"]
    old = read(DIR / "hidden_result.json")[str((True, D))]
    evidence = defaultdict(list)
    receipts = []
    for f, design, rev, idx in stream(True, range(6, 16), D):
        option, trace = run(f, design, rev, p)
        fixed, baseline = run(
            f, design, rev, read(DIR / "redacted.json")["True"]["fixed"]
        )
        if len(trace) < 2:
            raise ValueError("unknown start")
        arms, paid, c, rows = readout(f, design, rev)
        if trace[0] != list(map(lambda _: 1, arms)):
            raise ValueError("first allocation drift")
        label = key(features(c, *[[0, v] for v in paid]), p["axes"])
        evidence[label].append((idx, rev, trace, option, fixed, baseline[0]))
        receipts.append((option, fixed))
    for j, name in enumerate(("option", "fixed")):
        if round(mean(r[j] for r in receipts), 7) != old["summary"]["mean"][name]:
            raise ValueError("drift")
    # Choose the most supported observation where the inherited claim was
    # favourable. Scores of the new alternatives have not yet been evaluated.
    active = {k: v for k, v in evidence.items() if sum(r[4] - r[3] for r in v) > 0}
    group = max(active, key=lambda k: len(active[k]))
    base = evidence[group]
    remaining = {sum(map(sum, r[2][1:])) for r in base}
    (n,) = remaining
    choices = reachable([q for r in base for q in r[2][1:]], n)
    membership = {(idx, rev) for idx, rev, *rest in base}
    cases = []
    for f, design, rev, idx in stream(True, range(6, 16), D):
        if (idx, rev) not in membership:
            continue
        arms, paid, c, rows = readout(f, design, rev)
        if f.state.evaluations != len(rows):
            raise ValueError("input")
        outcomes = {}
        for decision in choices:
            v, h = run(f, design, rev, None, forced=[[1] * len(arms), list(decision)])
            outcomes[decision] = v
        cases.append((idx, rev, rows, outcomes))
    if [r[:2] for r in cases] != [r[:2] for r in base]:
        raise ValueError("order")
    cross = {}
    for d in choices:
        delta = [r[3][d] - s[3] for r, s in zip(cases, base)]
        cross[str(d)] = dict(
            mean=round(mean(delta), 9),
            wins=sum(q > 0 for q in delta),
            harms=sum(q < 0 for q in delta),
        )
    challenge = min(choices, key=lambda d: cross[str(d)]["mean"])
    study = dict(
        label=group,
        n=len(cases),
        independent_inputs=len(set(r[0] for r in cases)),
        branches={str(d): v for d, v in choices.items()},
        results=cross,
        challenge=challenge,
        previous=round(mean(r[4] - r[3] for r in base), 9),
        histogram=Counter(str(tuple(map(tuple, r[2][1:]))) for r in base),
    )
    return study, cases


def check():
    for off in (False, True):
        p = policies(off)
        if p["bare"] != p["2"] or p["independent"] != p["balanced"]:
            raise ValueError("model contribution drift")
    audit, cases = collect()
    put(BASE / "history.json", audit)
    print(audit["label"], audit["n"], audit["challenge"], audit["results"], flush=True)
    return audit, cases


if __name__ == "__main__":
    check()
