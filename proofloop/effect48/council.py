"""Build small distinctions using the local council. Replays use only receipts."""

from ..restore45 import voices as teacher
from ..duration45 import check as prior
from ..restore45.world import (
    early,
    read_modes,
    signs,
    observations,
    buy,
    episodes,
    parallel,
    develop,
)
from ..restore45.discover import code, SCHEDULES, expanded, counts
from .. import review45 as audit, retest45 as later, panels45, reserve45
from pathlib import Path
from functools import lru_cache
from unittest.mock import patch
from collections import Counter, defaultdict
from hashlib import sha256
import json, sys, random, math, itertools
import numpy as np

v = teacher.v
read, put, digest = v.read, v.put, v.digest
HERE = Path(__file__).parent
SRC = HERE.parent
LIVE = teacher.LIVE.parent / "effect-v48"
FACTS = "At a late fork we could switch from the default to a new action. Of 50 trajectories it could win 10, lose 9 and tie 31. The old learned signal led to 3 wins and 3 losses. Need to tell when a switch can affect the end and in which direction, before spending the last two actions."


def consult(live):
    def local(path):
        return read(
            Path("state/audit/remote48/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    qs = [
        "What prediction might indicate sensitivity without pretending it predicts direction?",
        "How might a new observation expose a likely loss rather than just count changes?",
        "Suggest a counterexample to a feature based on multiplying two noisy responses.",
    ]
    with patch.multiple(
        v.v36ask.advice.prior,
        ROOT32=HERE,
        LIVE=LIVE,
        FACTS=FACTS,
        QUESTIONS=qs,
        read=local,
    ):
        v.v36ask.advice.prior.adviser(live)


@lru_cache(60000)
def execute(src, r, p):
    z = teacher.old.compiler["interpret"](
        teacher.old.compiler["decode"](src, "bucket"), list(r), list(p)
    )
    if type(z) not in (int, bool) or abs(z) > 10000:
        raise ValueError("invalid return")
    return int(z)


def build(live):
    bank = {} if live else read(HERE / "sources.json")
    advice = read(HERE / "advice.json")
    rng = random.Random(4809)
    tests = [
        (
            tuple(rng.randint(-3, 3) for _ in range(3)),
            tuple(rng.randint(0, 50) for _ in range(4)),
        )
        for i in range(300)
    ]
    log = []
    programs = []
    for i in range(6):
        prompt = (
            FACTS
            + " "
            + advice["critic" + str(i % 3)]["answer"][:135]
            + " Write only Python def bucket(r,p): returning one small integer label. r has three signed trial ranks on a common scale, negative is better than original best. p has 4 values: nearest observed rank of current and alternate proposals then sum of ranks of 5 nearest for each, lower is better. Use only comparisons, if, min, max, len, sum, indexing. No imports, floats or loops. Look for "
            + [
                "action disagreement",
                "danger of losses",
                "robust improvement",
                "direction reversals",
                "cancellation",
                "lack of evidence",
            ][i]
            + " . Avoid repeating: "
            + json.dumps(log[-2:], sort_keys=True)
        )
        reply = v.request(
            LIVE if live else None,
            bank,
            "bucket" + str(i),
            prompt,
            48892 + i,
            194,
            0.36 + 0.079 * i,
        )
        src = "\n".join(
            t for t in reply.splitlines() if not t.strip().startswith(chr(96) * 3)
        ).strip()
        try:
            vals = [execute(src, r, p) for r, p in tests]
            names = {}
            signature = digest([names.setdefault(z, len(names)) for z in vals])
            if len(names) == 1 or any(q["signature"] == signature for q in programs):
                raise ValueError("constant or alias")
            item = dict(src=src, signature=signature, cells=len(names))
            programs.append(item)
        except Exception as e:
            item = dict(rejected=src[:135], reason=type(e).__name__)
        log.append(item)
        print("EVIDENCE48", i, item, flush=True)
    put(HERE / "sources.json", bank)
    put(HERE / "proposals.json", dict(programs=programs, log=log))


if __name__ == "__main__":
    live = len(sys.argv) > 1
    consult(live)
    build(live)
