"""The local models suggest only bounded functions of already observed ranks."""

from ..construct50 import council as prior
from pathlib import Path
import random, sys

c = prior.c
HOME = Path(__file__).parent
LIVE = prior.LIVE.parent / "timing-v51"
FACTS = (
    "A controller won 29 net comparisons with 29.5 after shuffling timing in groups. It missed all three cases needing a joint update of best point and coordinate ordering. "
    "Invent a falsifiable signal for when one short-lived sacrifice can open up a better follow-up point, based on already paid ranks and distances only."
)
QUESTIONS = [
    "How to tell if exploration is just a count effect?",
    "How to refute a rule for moving from a losing new point?",
    "How to tell whether to keep a prior choice when the best point just changed?",
]


def consult(active):
    with c.patch.multiple(
        prior, HERE=HOME, LIVE=LIVE, FACTS=FACTS, QUESTIONS=QUESTIONS
    ):
        prior.consult(active)


def build(active):
    bank = {} if active else c.read(HOME / "sources.json")
    advice = c.read(HOME / "advice.json")
    rng = random.Random(5109)
    rows = [
        (
            tuple(rng.randrange(-12, 13) for _ in range(3)),
            tuple(rng.randrange(2) for _ in range(4)),
        )
        for _ in range(420)
    ]
    log = []
    for j, name in enumerate(
        [
            "reversal",
            "contradiction",
            "durability",
            "losing detour",
            "direction",
            "avoid redundant features",
        ]
    ):
        prompt = (
            FACTS
            + " "
            + advice["critic" + str(j % 3)]["answer"][:130]
            + " Output ONLY def bucket(r,p): followed by return and ONE SHORT signed integer expression up to 36 tokens. Use only + - * comparisons and indexing. "
            "r[0..2] are latest three ranks relative to the previous best, smaller better, negative is promising. p[0..3] are bits: last new best, alternatives disagree, last close to best, best recently changed. Detect "
            + name
            + "."
        )
        src = c.v.request(
            LIVE if active else None,
            bank,
            "fork" + str(j),
            prompt,
            51063 + j,
            108,
            0.31 + 0.06 * j,
        )
        src = "\n".join(
            s for s in src.splitlines() if not s.strip().startswith(chr(96) * 3)
        ).strip()
        try:
            vals = [c.execute(src, r, p) for r, p in rows]
            seq = sorted(set(vals))
            assert len(seq) > 1
            signature = c.digest([seq.index(z) for z in vals])
            assert all(z.get("signature") != signature for z in log)
            item = dict(src=src, signature=signature)
        except Exception as ex:
            item = dict(reject=type(ex).__name__)
        log.append(item)
        print("COUNCIL51", j, item, flush=True)
    c.put(HOME / "sources.json", bank)
    c.put(HOME / "programs.json", log)


if __name__ == "__main__":
    live = len(sys.argv) > 1
    consult(live)
    build(live)
