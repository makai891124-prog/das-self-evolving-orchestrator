"""Local suggestions are hypotheses. Neither model sees any prospective instance."""

from ..scope41.blind import *
from ..review41 import review41

HOME = Path(__file__).parent
LIVE = LIVE41.parent / "resolve-v42"


def facts42():
    study = review41()
    cells = study["native"]["all"]
    h = read(SRC / "challenge41.json")
    n = h["omission"]["native"]["simple"]["omit"]["digits"]["outcome"]
    assert cells["paired"]["simple"] == [460, 333, 567] and n == [310, 330, 560]
    changed = 0
    for tag in SIZES41:
        for b in range(2):
            for k, rows in read(HOME41 / f"{tag}{b}.json").items():
                if k[-1] == "0":
                    changed += sum(
                        r["commit"] == 1 and r["recover"] == -1 for r in rows
                    )
    assert changed == 82
    return "Seven action generators can be reused or changed after each paid loss. The old tree beat a static rule 460 to 333 but lost 310 to 330 outside digit tasks. On 82 paths committing to its initial generator would win vs local search but stepwise changes lost. Against dynamic minimization of predicted loss rank the old tree won 368, lost 345. Seek a transferable test from the paid loss trajectory alone, with neither task identity nor unseen losses."


def ask(live):
    p = v36ask.advice.prior
    questions = [
        "Suggest a numeric sign of a regime where the incumbent generator should persist.",
        "Suggest a statistic that predicts when to abandon the historical action rule.",
        "Design a control that could falsify any improvement after a transfer.",
    ]

    def local(path):
        return read(
            Path("state/audit/remote42/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    with override.multiple(
        p, ROOT32=HOME, LIVE=LIVE, FACTS=facts42(), QUESTIONS=questions, read=local
    ):
        p.adviser(live)


if __name__ == "__main__":
    ask(len(sys.argv) > 1)
