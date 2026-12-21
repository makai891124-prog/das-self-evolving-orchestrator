from ..continuations import blind as old
from ..frames import adviser as prior
from ..frame_retest import read, put, Path, sys, override

HOME = Path(__file__).parent
LIVE = Path("../local-model-receipts/rejoin-v34")
FACTS = "Our deterministic search makes 14 initial observations then 4 adaptive queries. It retains a coordinate plus the largest score, which can include an inherited score not counted toward the current job. The last proposal flips a coordinate. A compressed comparison at positions 13 and 15 missed no payoff changes on two panels but missed 94 and 87 cases with different historical scores. Requiring 14 to 17 flagged all 2110 cases. The final value is the highest reward PAID on the current job. Consider verification of alternate executions."
QUESTIONS = [
    "Invent an experiment to find rare changes of final value without using a supplied list of critical cases.",
    "How can a verifier discover which part of two different executions permits it to omit future queries? Invent a falsification method.",
    "Design your own replacement criterion for a verifier when total verification cost, false equivalence and coverage may disagree.",
    "Propose an intervention on a search query that can either alter or preserve later decisions and reveal why.",
]


def launch(live=False):
    if old.seal() != read(old.ROOT / "freeze.json"):
        raise ValueError("old drift")

    def local(p):
        if p == Path("state/audit/remote32/assets.json"):
            p = Path("state/audit/remote34/assets.json")
        return read(p)

    with override.multiple(
        prior, ROOT32=HOME, LIVE=LIVE, FACTS=FACTS, QUESTIONS=QUESTIONS, read=local
    ):
        prior.adviser(live)


if __name__ == "__main__":
    launch(len(sys.argv) > 1)
