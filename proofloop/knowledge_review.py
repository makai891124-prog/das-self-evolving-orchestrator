"""Only isolated decisions can earn intrinsic credit. Keep trial receipts after a veto."""

import json
from .value.train import HERE, model, run, record


def decision():
    def read(name):
        return json.loads((HERE / (name + ".json")).read_bytes())

    policy = read("policy")
    f = model(policy["selected"]["worth"])
    a, b = read("transfer"), read("confirmation")

    def audit(panels):
        units = {}
        for batch, label in panels:
            d = batch["contrasts"][label]
            if d["net"] != sum(d["domains"]) or d["net"] != d["gross"] - d[
                "extra"
            ] * int(label.split("@")[1]):
                raise ValueError("price mismatch")
            for name, v in zip(batch["order"], d["domains"], strict=True):
                if name in units:
                    raise ValueError("reused domain")
                units[name] = v
        values = list(units.values())
        return dict(
            pass_gate=run(f, values, [0] * len(values)),
            net=sum(values),
            domains=len(values),
            regressions=[name for name, v in units.items() if v < 0],
        )

    def both(label):
        return audit([(a, label), (b, label)])

    outcomes = {
        k: both("off-" + k + "@100")
        for k in ("before", "prefix", "knn", "random", "both")
    }
    timing = audit([(b, "high-placebo@500")])
    exact = list(b["exact_numerators"].values())
    if b["totals"]["high"][1] != b["totals"]["placebo"][1]:
        raise ValueError("unmatched label budget")
    timing.update(
        exact_pass=run(f, exact, [0] * len(exact)),
        exact_sum=sum(exact),
        denominator=b["denominator"],
    )
    price = {}
    for name, batch in [("uci", a), ("pmlb", b)]:
        d = batch["contrasts"]["high-off@500"]
        saved = -d["extra"]
        if saved <= 0:
            raise ValueError("no savings")
        price[name] = dict(
            saved=saved,
            extra_regret=-d["gross"],
            first_positive_integer_fee=(-d["gross"]) // saved + 1,
        )
    reports = dict(
        isolated=outcomes,
        tool_toggle=audit([(b, "high-on@500")]),
        budget=both("high-off@500"),
        fixed=both("high-fixed@500"),
        timing=timing,
        price=price,
    )
    # Protocol obligations are supplied by the harness. The model defines the paired test.
    reports["credit"] = dict(
        predictor=outcomes["before"]["pass_gate"],
        feedback=outcomes["prefix"]["pass_gate"],
        allocation=all(
            [
                timing["pass_gate"],
                timing["exact_pass"],
                reports["budget"]["pass_gate"],
                reports["fixed"]["pass_gate"],
            ]
        ),
        superiority=all(v["pass_gate"] for v in outcomes.values())
        and reports["tool_toggle"]["pass_gate"],
    )
    return reports


if __name__ == "__main__":
    report = decision()
    record("review", report)
    print(report["credit"])
