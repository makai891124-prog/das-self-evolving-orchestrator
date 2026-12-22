"""Local hypotheses. Only scored trajectories establish usefulness."""

from .panel import *


def facts():
    cert = read(SRC / "conflict42.json")["first"][0]
    s = read(SRC / "retest42.json")["native"]["all"]
    assert cert["collisions"] == 45 and s["bare"]["paired"]["single"] == [49, 58, 1509]
    return "There are 45 groups where the same progress scalar on the same type of optimization had opposite consequences for switching action rules. Removing an upstream tool reversed wins minus losses from 184 to -9. Only paid (position matrix X, loss column y in time order) are available. Lower loss wins. No task labels, future answers or policy identity. We can fork each past episode into four intermediate action rules and four later continuations each."


def ask(live):
    p = v36ask.advice.prior
    q = [
        "Propose one executable numerical reduction of X and y that might explain which changes work.",
        "Invent a specific counterexample to a claim that many continuations imply useful future choices.",
        "Propose a test to show that a new readout uses the pairing of points and losses, using paid observations alone.",
    ]

    def local(path):
        return read(
            Path("state/audit/remote43/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    with override.multiple(
        p, ROOT32=HERE, LIVE=TRACES, FACTS=facts(), QUESTIONS=q, read=local
    ):
        p.adviser(live)


if __name__ == "__main__":
    ask(len(sys.argv) > 1)
