"""Evaluate scoped revocation separately from search and routing."""

from .scope.blind import *
from .account33 import total


def summarize36(entries):
    a = total([e["summary"] for e in entries])
    counts = Counter()
    rows = []
    for e in entries:
        rows.extend(e["records"])
        counts.update(e["scope"]["counts"])
    n = a["n"]
    assert len(rows) == n
    for z in rows:
        assert z["delta"]["v31"] == z["effect"] * z["picks"][2]
        assert z["delta"]["v35"] == z["effect"] * (z["picks"][2] - 1)
    passed = all(
        a["point"][k][0] > a["point"][k][1] for k in ("v31", "v35", "type")
    ) and all(w > l for v in a["paid"].values() for w, l, t in v.values())
    return dict(
        solver=a,
        net_pass=passed,
        scope=counts,
        heads=dict(
            zip([*HEADS, "type"], [sum(z["picks"][j] for z in rows) for j in range(4)])
        ),
        checkpoints=[v34.old.count(z["earlier"][j] for z in rows) for j in range(3)]
        + [a["point"]["v31"]],
    )


def review():
    if seal36() != read(HERE / "freeze.json"):
        raise ValueError("seal")
    raw = {tag: read(HERE / (tag + ".json")) for tag in TAGS}
    domains = {t: summarize36(list(d.values())) for t, d in raw.items()}
    panels = {k: summarize36([d[k] for d in raw.values()]) for k in raw["bits"]}
    cells = [v for d in raw.values() for v in d.values()]
    overall = summarize36(cells)
    s = overall["scope"]
    if overall["solver"]["n"] != 3840:
        raise ValueError("holdout size")
    gate = s["calibrated_misread"] == 0 and s["calibrated_calls"] < s["ordered"]
    ok = all(summarize36([v])["net_pass"] for v in cells)
    report = dict(
        solver_pass=ok, skip_pass=gate, all=overall, domains=domains, panels=panels
    )
    put(HERE.parent / "review36.json", report)
    print(ok, gate, overall["solver"]["point"], s)


if __name__ == "__main__":
    review()
