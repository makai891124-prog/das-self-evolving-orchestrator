from ..rejoin import blind as v34
from ..frames import adviser as prior
from ..frame_retest import read, put, Path, sys, override

ROOT = Path(__file__).parent
LIVE = Path("../local-model-receipts/behavior-v35")
FACTS = "Deterministic search stores a point and its high score. A query flips one coordinate of that point. Observing a reward >= that score overwrites the point and score. The job reports its highest paid reward separately. Two executions have three query steps left or fewer. A test requiring identical record, paid best and next query stopped zero times on 2154 boundary cases. On 6720 other cases this test saved no more objective calls than exact query caching."
QUESTIONS = [
    "Invent an observable test of equal future behavior while state differs. State the scope and a way to refute it.",
    "How could you infer when a different query has the same effect without invoking the expensive objective? Invent a procedure using a public query adapter and execution logs.",
    "Design hard counterfactual interventions on the decision process that cause plausible tests to fail.",
    "Propose a standard of evidence for replacing a cache with a new verifier. Distinguish accurate but vacuous claims.",
]


def run(live=False):
    if v34.seal34() != read(v34.HOME / "freeze.json"):
        raise ValueError("v34 drift")

    def local(p):
        if p == Path("state/audit/remote32/assets.json"):
            p = Path("state/audit/remote35/assets.json")
        return read(p)

    with override.multiple(
        prior, ROOT32=ROOT, LIVE=LIVE, FACTS=FACTS, QUESTIONS=QUESTIONS, read=local
    ):
        prior.adviser(live)


if __name__ == "__main__":
    run(len(sys.argv) > 1)
