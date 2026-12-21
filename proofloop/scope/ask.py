"""Use the pinned local reasoner on the reconstructed receipts."""

from .cases import *


def facts():
    records = read(HERE / "replay.json")
    late = Counter(
        "/".join(r["counter"]["prefix"]) for r in records if r["kind"] == "late"
    )
    count = sum(r["kind"] == "pass_bad" and bool(r["first"]) for r in records)
    return (
        "An optimizer retains one high score. It tries a coordinate flip, accepts non-worse results and separately reports best reward bought on this job. Two histories appeared interchangeable. 23 counterexamples only split when the third action could change. Frequent distinguishing sequences "
        + str(late.most_common(4))
        + ". A shortcut skipped 13 pairs, 6 were wrong and "
        + str(count)
        + " of those failed a one-edit test. "
    )


QUESTIONS = [
    "Invent a way to expand available interventions and design a useful counterexample.",
    "Propose a way to choose how far into the future to test and when to invalidate a claim.",
    "Propose a criterion for reusing, retesting and discarding prior predictions while avoiding vacuous success.",
    "Suggest trainable front-end features to choose between the frozen solver and a query edit. No future observations are available.",
]


def run(live=False):
    def local(p):
        if p == Path("state/audit/remote32/assets.json"):
            p = Path("state/audit/remote36/assets.json")
        return read(p)

    with override.multiple(
        advice.prior,
        ROOT32=HERE,
        LIVE=LIVE36,
        FACTS=facts(),
        QUESTIONS=QUESTIONS,
        read=local,
    ):
        advice.prior.adviser(live)


if __name__ == "__main__":
    run(len(sys.argv) > 1)
