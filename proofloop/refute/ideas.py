"""Reuse the pinned local reasoner and versioned observations."""

from ..options.blind import *
from ..options import blind as v37

HOME = Path(__file__).parent
LIVE = LIVE37.parent / "refute-v38"
PROMPTS = [
    "Design a surprising counterexample generator to test whether a controller uses evidence. You may invent a falsification principle.",
    "Design an executable intervention to expose self-confirmation caused by selective logging, without being told how to select.",
    "Propose a way to distinguish an effect of doing something from a change in reports, when both actions can be replayed.",
]


def facts():
    s = read(ROOT37 / "audit/sensitivity.json")["samples"]
    b = read(SRC / "mirror37.json")
    assert len(s) == 12 and all("PROBE" in r["sample"]["text"] for r in s)

    def net(k):
        return sum(
            v["counts"][k]["abs"][0] - v["counts"][k]["abs"][1]
            for name, v in b.items()
            if name.startswith("bits")
        )

    return f"A controller always chose PROBE in {len(s)} trials despite histories of all wins, ties or losses. Under physical binary recoding, the gain of an action changed from {net('native')} to {net('mirror')} net wins. A new router chooses between two optimizers A and B for the next task after seeing a short history E of signs of B vs A on preceding paired trials (1 win, -1 loss, 0 tie)."


def generate(live=False):
    assert seal37() == read(ROOT37 / "freeze.json")

    def local(p):
        return read(
            Path("state/audit/remote38/assets.json")
            if p == Path("state/audit/remote32/assets.json")
            else p
        )

    with override.multiple(
        v36ask.advice.prior,
        ROOT32=HOME,
        LIVE=LIVE,
        FACTS=facts(),
        QUESTIONS=PROMPTS,
        read=local,
    ):
        v36ask.advice.prior.adviser(live)


if __name__ == "__main__":
    generate(len(sys.argv) > 1)
