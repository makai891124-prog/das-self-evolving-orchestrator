"""Coordinate programs are data and run only inside the existing expression interpreter."""

from ..effect48 import council as c
from pathlib import Path
import sys, random, json

HERE = Path(__file__).parent
LIVE = c.LIVE.parent / "construct-v50"
FACTS = (
    "A precommitted reserve could not beat 45 freshly built final points even under perfect routing. "
    "There were zero common consequential choices after tool withdrawal. "
    "Invent a last action on a discrete or continuous vector by ranking coordinates relative "
    "to the best paid point. No coordinates or task identifiers are privileged."
)
QUESTIONS = [
    "How might lessons from paid differences define a coordinate change?",
    "What test would refute the utility of updating a move after the last observation?",
    "When might a successful old move damage future performance?",
]


def consult(live):
    def source(p):
        return c.read(
            HERE / "assets.json" if p == Path("state/audit/remote32/assets.json") else p
        )

    with c.patch.multiple(
        c.v.v36ask.advice.prior,
        ROOT32=HERE,
        LIVE=LIVE,
        FACTS=FACTS,
        QUESTIONS=QUESTIONS,
        read=source,
    ):
        c.v.v36ask.advice.prior.adviser(live)


def build(live):
    bank = {} if live else c.read(HERE / "sources.json")
    advise = c.read(HERE / "advice.json")
    rng = random.Random(5001)
    tests = [
        (
            (rng.randrange(8), rng.randrange(9), rng.randrange(-4, 5)),
            tuple(rng.randrange(2) for j in range(4)),
        )
        for i in range(400)
    ]
    programs = []
    log = []
    for i, what in enumerate(
        [
            "counterfactual gain",
            "uncertain coordinate",
            "signed improvement",
            "stale memory",
            "untried change",
            "robust transfer",
        ]
    ):
        prompt = (
            FACTS
            + " "
            + advise["critic" + str(i % 3)]["answer"][:150]
            + " Return only Python def bucket(r,p): producing a small signed INTEGER priority to flip one coordinate, higher wins. "
            "r[0],r[1] count top 8 and worst 8 points differing from best at this coordinate, r[2] is signed evidence for changing it from close trajectory pairs (-4..4). "
            "Four bits p[0..3] say last point differs from best here, last improved, last changed this coordinate, old proposal differs here. "
            "Use only + - * comparisons min max and indexing, no imports, no loops, no division. Try "
            + what
            + "."
        )
        src = c.v.request(
            LIVE if live else None,
            bank,
            "priority" + str(i),
            prompt,
            50328 + i,
            160,
            0.24 + 0.064 * i,
        )
        src = "\n".join(
            z for z in src.splitlines() if not z.strip().startswith(chr(96) * 3)
        ).strip()
        try:
            vals = [c.execute(src, r, p) for r, p in tests]
            seq = sorted(set(vals))
            assert len(seq) > 1
            signature = c.digest([seq.index(z) for z in vals])
            assert all(z["signature"] != signature for z in programs)
            item = dict(src=src, signature=signature)
            programs.append(item)
        except Exception as e:
            item = dict(reject=type(e).__name__)
        log.append(item)
        print("COUNCIL50", i, item, flush=True)
    c.put(HERE / "sources.json", bank)
    c.put(HERE / "programs.json", dict(log=log, programs=programs))


if __name__ == "__main__":
    active = len(sys.argv) > 1
    consult(active)
    build(active)
