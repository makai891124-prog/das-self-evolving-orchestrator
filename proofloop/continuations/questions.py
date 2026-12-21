"""Run the archived second specialist interface on the new observations."""

from ..frames import adviser as prior
from ..frame_retest import check, read, put, Path, sys, override

ROOT = Path(__file__).parent
LIVE = Path("../local-model-receipts/continuations-v33")
NEWS = "On 1920 new search trials correcting input order removed 1012 deviations in query paths. The whole candidate won 19 and lost 64 versus the incumbent. Paying for history instead of another restart reversed the measured gains. Each decision can erase a record, reuse its old point and score, pay for its value again, or search locally. Only 4 calls remain after the first 14 measurements."
GOALS = [
    "Design your own experiment to identify differences between past records that matter. No labeled examples are available.",
    "Invent a principle to infer when records become interchangeable and a procedure to refute it.",
    "What outcome evidence warrants trusting a proposed update when the environment might change? Propose a test not relying on example answers.",
    "How should a system learn to stop paying for history from its own experimental receipts?",
]


def ask(live=False):
    if check() != read(ROOT.parent / "retest32.json"):
        raise ValueError("old experiments changed")

    def local(p):
        if p == Path("state/audit/remote32/assets.json"):
            p = Path("state/audit/remote33/assets.json")
        return read(p)

    with override.multiple(
        prior, ROOT32=ROOT, LIVE=LIVE, FACTS=NEWS, QUESTIONS=GOALS, read=local
    ):
        prior.adviser(live)


if __name__ == "__main__":
    ask(len(sys.argv) > 1)
