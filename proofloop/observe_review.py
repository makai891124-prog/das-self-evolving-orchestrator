"""Separate prospective decision value, timing, and tool substitution."""

from .observe.journal import HERE, read, put
from .observe.gate import synthesize, guard
from .summit.program import parse


def review():
    policy = read(HERE / "trained.json")
    gate = synthesize()
    if gate != read(HERE / "gate.json"):
        raise ValueError("changed evaluator")
    fn = parse(gate["text"], "judge")
    reports = [read(HERE / (k + ".json")) for k in ("r", "p")]
    names = [n for r in reports for n in r["order"]]
    if len(names) != len(set(names)):
        raise ValueError("repeated domain")
    if any(n in read(HERE / "failures.json") for n in names):
        raise ValueError("old domain")
    verdict = {}
    for key in reports[0]["contrasts"]:
        a, b = key.split("-")
        domain = [r["domains"][n] for r in reports for n in r["order"]]
        losses, reference, charges, baseline = [
            [v[k][i] for v in domain] for k, i in [(a, 0), (b, 0), (a, 1), (b, 1)]
        ]
        if charges != baseline:
            raise ValueError("unmatched budget")
        endpoints = [r["contrasts"][key] for r in reports]
        gains = [q - p for p, q in zip(losses, reference)]
        if sum(gains) != sum(row["net"] for row in endpoints):
            raise ValueError("inconsistent ledger")
        verdict[key] = dict(
            accepted=guard(fn, losses, reference, charges, baseline),
            net=sum(gains),
            wins=sum(x > 0 for x in gains),
            regressions=[n for n, x in zip(names, gains) if x < 0],
            flips=sum(
                1
                for i in range(2)
                if endpoints[0]["by_direction"][i] * endpoints[1]["by_direction"][i] < 0
            ),
            reversal=endpoints[0]["net"] * endpoints[1]["net"] < 0,
        )

    def claim(*keys):
        return all(verdict[k]["accepted"] for k in keys)

    # Post-trial method audit. The raw comparisons were fixed before loading new tables.
    source = read(HERE / "old_domains.json")
    diagnostic = {}
    for k, rows in source.items():
        diagnostic[k] = {}
        for key in ("initial", "previous", "prefix", "blind", "null"):
            diagnostic[k][key] = [r[key] - r["final"] for r in rows]
    prices = sorted(policy["prices"])
    return dict(
        sensitivity=dict(
            samples=len(prices),
            minimum=prices[0],
            maximum=prices[-1],
            median_pair=prices[len(prices) // 2 - 1 : len(prices) // 2 + 1],
        ),
        protocol=dict(
            selected=policy["selected"],
            budget=policy["budget"]["bid"],
            orientation=policy["budget"]["sign"],
        ),
        claims=dict(
            stages=claim("s2-s1", "s3-s2", "final-s3"),
            selection=claim("final-knn", "final-both", "final-previous"),
            feedback=claim("final-prefix", "final-blind", "final-null"),
            timing=claim("learned-swap", "learned-final"),
            withdrawal=claim("learned-on_knn", "learned-on_both"),
        ),
        domain_count=len(names),
        diagnostic=diagnostic,
        comparisons=verdict,
    )


if __name__ == "__main__":
    result = review()
    print(result["claims"], result["sensitivity"])
    put(HERE / "review.json", result)
