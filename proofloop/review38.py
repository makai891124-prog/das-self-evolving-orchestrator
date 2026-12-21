"""Distinguish interventions on reports, physical trials and the memory passed on."""

import numpy as np
from sklearn.datasets import load_digits
from .pair38 import *


def count(values):
    c = Counter(values)
    assert set(c) <= {-1, 0, 1}
    return [c[1], c[-1], c[0]]


def summary38(groups):
    trials = [(g, t) for g in groups for t in g["outcomes"]]
    ctrl = groups[0]["controls"]
    points = {k: count(t["control"][k] for g, t in trials) for k in ctrl}
    restarts = {k: count(t["paid"][k] for g, t in trials) for k in trials[0][1]["paid"]}
    changes = {k: sum(g["move"] != g["controls"][k] for g in groups) for k in ctrl}
    performance = [
        count(t["pair"] * g["stages"][i] for g, t in trials) for i in range(4)
    ]
    pairs = count(t["pair"] for g, t in trials)
    next_task = count(t["future"] for g, t in trials)
    carry = count(t["future"] for g, t in trials if not t["pair"])
    deployed = count(t["future"] * g["move"] for g, t in trials)
    flags = Counter()
    for g in groups:
        a = g["alarm"]
        for k, v in g["claims"].items():
            flags.update(
                {
                    k + "_alarm_false": int(a and not v),
                    k + "_miss": int(not a and v),
                    k + "_cases": v,
                }
            )
        flags.update(
            alarm=a,
            empty=g["discarded"],
            claims_up=int(sum(g["seen"]) > 0),
            full_up=int(sum(g["e"]) > 0),
            selected_B=g["move"],
        )
        if a:
            flags.update(overturned=int(sum(t["pair"] for t in g["outcomes"]) <= 0))
    assert all(t["memory"] or t["future"] == 0 for _, t in trials)
    assert all(t["path"] or not (t["memory"] or t["pair"]) for _, t in trials)
    for g, t in trials:
        assert all(
            t["control"][k] == (g["move"] - g["controls"][k]) * t["pair"] for k in ctrl
        )
    return dict(
        groups=len(groups),
        n=len(trials),
        calls=len(groups) * 13 * 18,
        control=points,
        paid=restarts,
        decisions=changes,
        stages=performance,
        selected_next=deployed,
        raw_B_over_A=pairs,
        physical_changes=sum(t["path"] for g, t in trials),
        different_memory=sum(t["memory"] for g, t in trials),
        next_task=next_task,
        tied_now_then=carry,
        report=flags,
        corrected_over_filtered=count(
            t["pair"] * (g["controls"]["corrected"] - g["controls"]["filtered"])
            for g, t in trials
        ),
        corrected_over_filtered_next=count(
            t["future"] * (g["controls"]["corrected"] - g["controls"]["filtered"])
            for g, t in trials
        ),
    )


def inspect_rule():
    f = decode(read(HOME / "chosen.json")["judge"]["program"], "object")
    c = Counter()
    for e in product([-1, 0, 1], repeat=4):
        for mask in range(1, 16):
            s = tuple(x for i, x in enumerate(e) if mask >> i & 1)
            target = sum(s) > 0 >= sum(e)
            c.update(total=1, positive=int(target), wrong=int(flag(f, e, s) != target))
    return c


def result38():
    assert seal() == read(HOME / "freeze.json")
    data = {t: read(HOME / (t + ".json")) for t in DOMAINS}
    fingerprints = {
        tag: {k: fingerprint(g) for k, g in d.items()} for tag, d in data.items()
    }
    by_code = {}
    for flip in (0, 1):
        eligible = [t for t in DOMAINS if not flip or t != "bbob"]
        panels = {
            k: summary38([g for t in eligible for g in data[t][k]])
            for k in data["bits"]
            if k.endswith(str(flip))
        }
        domains = {
            t: summary38(
                [g for k, v in data[t].items() if k.endswith(str(flip)) for g in v]
            )
            for t in eligible
        }
        combined = summary38(
            [
                g
                for t in eligible
                for k, v in data[t].items()
                if k.endswith(str(flip))
                for g in v
            ]
        )
        by_code[("native", "mirror")[flip]] = dict(
            combined=combined, domains=domains, panels=panels
        )

    def net(r):
        return r[0] - r[1]

    n = by_code["native"]
    conditions = {
        "strict_panels": all(
            net(p[f][k]) > 0
            for p in n["panels"].values()
            for f in ["control", "paid"]
            for k in ["archive", "v37"]
        ),
        "without_evidence": all(
            net(p["control"]["blind"]) > 0 for p in n["panels"].values()
        ),
        "unrelated": net(n["combined"]["control"]["other"]) > 0,
        "no_domain_loss": all(
            net(p["control"][k]) >= 0
            for p in n["domains"].values()
            for k in ["archive", "v37"]
        ),
        "mirror": net(by_code["mirror"]["combined"]["control"]["archive"]) > 0,
    }
    examples = {}
    shifts = {}
    for t, d in data.items():
        if t != "bbob":
            pairs = [
                (a, b)
                for k in d
                if k.endswith("0")
                for a, b in zip(d[k], d[k[:-1] + "1"], strict=True)
            ]
            assert all((x["i"], x["u"]) == (y["i"], y["u"]) for x, y in pairs)
            shifts[t] = [len(pairs), sum(a["move"] != b["move"] for a, b in pairs)]
        for k, groups in d.items():
            for i, g in enumerate(groups):

                def keep(name, j=-1):
                    examples.setdefault(name, [t, k, i, j])

                if g["alarm"]:
                    keep("report")
                if g["claims"]["net"] != g["claims"]["amount"]:
                    keep("scale")
                if g["move"] != g["controls"]["veto"]:
                    keep("appeal")
                for j, r in enumerate(g["outcomes"]):
                    if not r["pair"] and r["future"]:
                        keep("delayed", j)
                    if r["pair"] * r["future"] < 0:
                        keep("reversal", j)
                    if r["control"]["other"] < 0:
                        keep("harmful_use", j)
    return dict(
        **by_code,
        rule=inspect_rule(),
        checks=conditions,
        pass_all=all(conditions.values()),
        examples=examples,
        shifts=shifts,
        hashes=fingerprints
    )


if __name__ == "__main__":
    d = result38()
    put(SRC / "review38.json", d)
    print(d["checks"], d["examples"])
