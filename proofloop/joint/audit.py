"""Collect actual decision and query costs before eliciting an explanation."""

import numpy as np
from sklearn.datasets import load_digits
from ..refute.blind import *
from ..refute import blind as v38
from math import log1p


ROOT = Path(__file__).parent
RECEIPTS = LIVE.parent / "joint-v39"
TYPES = ("bits", "bbob", "cuts", "digits")


@lru_cache(None)
def fixed():
    return read(ROOT37 / "weights.json")["snapshots"][-1]


def training_cases(batch, off, flip, cap=None):
    f = policies()[0]
    for tag in TYPES:
        cases = list_inputs(tag, batch, off, flip, cap)
        for i, u, task in cases:
            p = play(f, task(0, 0), None, 0, False)[0]
            yield tag, i, u, f, p, [task(1, 11 + 5 * j) for j in range(3)]


def list_inputs(tag, batch, off, flip, cap):
    for n, (i, u, task) in enumerate(
        v38.inputs(tag, batch, off, flip and tag != "bbob")
    ):
        if (
            cap is None
            or n % max(1, dict(bits=50, bbob=48, cuts=20, digits=30)[tag] // cap) == 0
        ):
            yield i, u, task


def telemetry():
    assert v38.seal() == read(HOME / "freeze.json")
    d = read(HOME / "ceiling.json")
    result = {}
    for tag, i, u, f, p, rows in training_cases(0, False, False, 5):
        c = result.setdefault(tag, Counter())
        seen = set()
        first = None
        for r in rows:
            y, m, log = trajectory(f, r, p, fixed())
            before = len(seen)
            seen.update(x for y, x in log)
            c.update(
                physical_rows=18,
                repeated=18 + before - len(seen),
                improved=int(first is not None and y < first - 1e-9),
            )
            first = y if first is None else min(first, y)
        c["jobs"] += 1
    answer = dict(traces=result, previous=[v["aggregate"] for v in d.values()])
    print(answer, flush=True)
    return answer


def facts():
    a = read(ROOT / "costs.json")
    return (
        "Minimization. For four targets the old router spent one shared 18-evaluation history and eight 18-evaluation calibration runs on another instance, leaving one run per target. Same budget allows a shared history and three runs per target. Even perfect selection between the two original single trials had signed upper bounds "
        + str(a["previous"])
        + ". Measured three-run activity, exact query identities measured in executed space: "
        + str(a["traces"])
        + ". Deterministic objectives, no derivatives. Every query on the target is a valid solution."
    )


QUESTIONS = [
    "Identify the bottleneck from the receipts and propose a redesign. What could provide learning and immediate reward together?",
    "Invent a vector operation using a short archive of paid points that could generate useful new descendants. Describe its actual arithmetic.",
    "How could a program falsify a claim that an observed improvement came from acquiring information, rather than additional samples?",
    "Propose a falsifiable test that a query gives access to future choices beyond its immediate score.",
]


def advise(live=False):
    put(ROOT / "costs.json", telemetry())

    def local(p):
        return read(
            Path("state/audit/remote39/assets.json")
            if p == Path("state/audit/remote32/assets.json")
            else p
        )

    with override.multiple(
        v36ask.advice.prior,
        ROOT32=ROOT,
        LIVE=RECEIPTS,
        FACTS=facts(),
        QUESTIONS=QUESTIONS,
        read=local,
    ):
        v36ask.advice.prior.adviser(live)


if __name__ == "__main__":
    advise(len(sys.argv) > 1)
