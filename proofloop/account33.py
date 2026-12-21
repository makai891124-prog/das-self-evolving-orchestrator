"""Aggregate paired comparisons under the safeguards frozen in Protocol.md."""

from .continuations.blind import *
from .continuations.verdict import ballots


def total(values):
    v = values[0]
    if isinstance(v, dict):
        return {k: total([r[k] for r in values]) for k in v}
    if isinstance(v, list):
        return [total(list(t)) for t in zip(*values, strict=True)]
    return sum(values)


def aggregate(s):
    def score(k):
        return total([v[k]["point"] for v in s])

    regimes = [score(k)["v31"] for k in ("stable", "changed")]
    paid = total([v["all"]["paid"] for v in s])
    checks = {k: a > b for k, (a, b, t) in zip(["stable_v31", "changed_v31"], regimes)}
    for h, v in paid.items():
        for name in ["near", "original"]:
            w, l, t = v[name]
            checks[name + "_" + h] = w >= l
    return dict(
        paired=score("all"),
        regimes=regimes,
        paid=paid,
        ballots=ballots(regimes),
        safeguards=checks,
        edited=total([v["counterfactual"]["all"] for v in s]),
        rules=total([v["counterfactual"]["test"] for v in s]),
        overrides=sum(v["all"]["overrides"] for v in s),
    )


def main():
    if seal() != read(ROOT / "freeze.json"):
        raise ValueError("seal")
    data = {t: read(ROOT / (t + ".json")) for t in TAGS}
    for group in data.values():
        for p in group.values():
            if readback(summarize(p["rows"])) != p["all"]:
                raise ValueError("mismatched totals")
    settings = {k: aggregate([d[k] for d in data.values()]) for k in ("False", "True")}
    promote = all(all(p["safeguards"].values()) for p in settings.values())
    joint = aggregate([v for group in data.values() for v in group.values()])
    domains = {t: aggregate(list(d.values())) for t, d in data.items()}
    result = dict(promote=promote, combined=joint, withdrawn=settings, domains=domains)
    print(
        promote, joint["paired"]["v31"], joint["regimes"], joint["paid"]["1_0"]["near"]
    )
    put(ROOT.parent / "account33.json", result)


def readback(obj):
    import json

    return json.loads(json.dumps(obj))


if __name__ == "__main__":
    main()
