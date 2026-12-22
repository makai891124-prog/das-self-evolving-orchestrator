"""Local proposals are interpreted in the restricted language from earlier work."""

from ..effect48 import council as c
from . import __file__ as local_file
from pathlib import Path
import sys, random, json

HERE = Path(local_file).parent
LIVE = c.LIVE.parent / "future-v49"
FACTS = (
    "At a paid decision point two policies allowed feedback on 35 vs 39 trials but "
    "only 7 were shared. Eight of ten wins came from two task families. Choose a signal "
    "after buying a probe that can decide whether to use a reserved point or continue. "
    "Never see future values. A high rate of decision changes may still do harm."
)
ASK = [
    "How could we expose false option value from selection bias?",
    "What rank pattern might predict that a new point should change the next purchase?",
    "What would falsify a purportedly portable signal driven by two families?",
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
        QUESTIONS=ASK,
        read=source,
    ):
        c.v.v36ask.advice.prior.adviser(live)


def build(live):
    bank = {} if live else c.read(HERE / "sources.json")
    advice = c.read(HERE / "advice.json")
    rng = random.Random(49001)
    tests = []
    for _ in range(800):
        y = [rng.randrange(54) for _ in range(3)]
        tests.append(
            (
                tuple(y),
                (
                    min(y + [rng.randrange(9)]),
                    rng.randrange(51),
                    rng.randrange(51),
                    rng.randrange(1, 6),
                ),
            )
        )
    records = []
    programs = []
    for i in range(6):
        prompt = (
            FACTS
            + " "
            + advice["critic" + str(i % 3)]["answer"][:170]
            + " Write only Python def bucket(r,p): returning 0 or 1. r contains ranks of "
            "last three purchases (third is probe), 0 is best, 52 worst. p contains "
            "previous best rank BEFORE probe, ranks of nearest past points to probe "
            "and to default, then number of distinct proposals. Use if, comparisons, "
            "min,max,sum,indexing. No imports or loops. Invent a test for "
            + [
                "option loss",
                "whether to return",
                "failed momentum",
                "novel gain",
                "rank reversal",
                "ambiguity",
            ][i]
            + "."
        )
        src = c.v.request(
            LIVE if live else None,
            bank,
            "signal" + str(i),
            prompt,
            49292 + i,
            182,
            0.28 + 0.07 * i,
        )
        src = "\n".join(
            l for l in src.splitlines() if not l.strip().startswith(chr(96) * 3)
        ).strip()
        try:
            values = [c.execute(src, r, p) for r, p in tests]
            if set(values) != {0, 1}:
                raise ValueError("not binary")
            signature = c.digest([z ^ values[0] for z in values])
            if any(t["signature"] == signature for t in programs):
                raise ValueError("alias")
            item = dict(src=src, signature=signature)
            programs.append(item)
        except Exception as e:
            item = dict(rejected=type(e).__name__)
        records.append(item)
        print("COUNCIL49", i, item, flush=True)
    c.put(HERE / "sources.json", bank)
    c.put(HERE / "signals.json", dict(programs=programs, records=records))


if __name__ == "__main__":
    is_live = len(sys.argv) > 1
    consult(is_live)
    build(is_live)
