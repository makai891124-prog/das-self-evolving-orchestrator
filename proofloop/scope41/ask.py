"""Ask the paired local models to diagnose the fixed-comparator receipts."""

from .replay import *


def facts():
    z = read(HOME41 / "diagnosis.json")
    return (
        "A seven-program optimizer lost 352 cases to fixed equal-cost local search. For each loss classify the BEST of seven: beat/tie/lose. A simple paid bit flag already beats the trained router. Changing only the seven random tapes twice (same local reference, identical measured prefix) yields other_tape_wins. conflict means original and altered tapes both have winners but disjoint winning sets. Counts "
        + json.dumps(z["stats"], sort_keys=True)
        + ". At each step we know the measured archive of points with losses and may compare proposed locations for free before paying for ONE loss. Minimize loss. No access to the future."
    )


def run(live):
    q = [
        "Which failure counts cannot be treated as lack of ability? Propose an executable counterexample.",
        "Describe ONE specific numerical test of which proposed edit would improve the incumbent, using distances or signed directions in past paid data.",
        "What counterfactual test can separate useful candidate information from simply suppressing duplicate queries?",
        "Propose an adversarial way to falsify the value of a router looking at candidate statistics.",
    ]

    def local(p):
        return read(
            Path("state/audit/remote41/assets.json")
            if p == Path("state/audit/remote32/assets.json")
            else p
        )

    with override.multiple(
        v36ask.advice.prior,
        ROOT32=HOME41,
        LIVE=LIVE41,
        FACTS=facts(),
        QUESTIONS=q,
        read=local,
    ):
        v36ask.advice.prior.adviser(live)


if __name__ == "__main__":
    run(len(sys.argv) > 1)
