"""Pinned specialist model. Text supplies proposals, never authority over the verifier."""

from .history import *


def facts():
    v = read(SRC / "review36.json")
    cuts = v["domains"]["cuts"]["solver"]["point"]["v31"]
    totals = Counter()
    for t in TAGS:
        for c in read(SRC / ("pared_" + t + ".json"))["counts"].values():
            totals.update(c)
    return f"In {totals['ties']} paired optimizer histories an early decision missed {totals['short_time_miss']} future splits and invented {totals['short_time_false']} splits. Restoring time but not removed edits still missed {totals['full_time_miss']}. An online router improved binary problems but on cuts won {cuts[0]} and lost {cuts[1]}, though both domains have thresholded coordinates. Budget per problem 18 queries. The baseline buys 14 prefix observations, then 4 adaptive queries changing one coordinate of a retained point each time. "


QUESTIONS = [
    "Propose a genuinely different intervention for a vector optimizer and a small falsifier.",
    "How should an optimizer decide to pay for one observation before selecting an action instead of committing now?",
    "Invent a criterion to retain new actions after comparing gains, regressions and out-of-domain failures.",
    "Give a criticism of rewarding any observation change as improvement and a prompt for proposing a different action.",
]


def run(live=False):
    check()

    def local(p):
        if p == Path("state/audit/remote32/assets.json"):
            p = Path("state/audit/remote37/assets.json")
        return read(p)

    with override.multiple(
        v36ask.advice.prior,
        ROOT32=ROOT37,
        LIVE=LIVE37,
        FACTS=facts(),
        QUESTIONS=QUESTIONS,
        read=local,
    ):
        v36ask.advice.prior.adviser(live)


if __name__ == "__main__":
    run(len(sys.argv) > 1)
