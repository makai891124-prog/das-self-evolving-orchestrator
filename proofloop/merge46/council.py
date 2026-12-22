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
LIVE = teacher.LIVE.parent / "merge-v46"
FACTS = "Out of 109 opportunities, splitting histories by trial ranks and candidate equalities preserved a possible win 109 times in retrospect, but only 73 on held-out groups. A constant action preserved 81, yet with full visibility thereafter it won 14 and lost 105 among all 480 cases."


def consult(live):
    def local(path):
        return read(
            Path("state/audit/remote46/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    qs = [
        "What is the smallest difference likely to change the value of a candidate action?",
        "Suggest a counterexample to a learned distinction that appears perfect after a split.",
        "What compressed feature could transfer to unseen tasks when score units differ?",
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
    rng = random.Random(4609)
    tests = [
        (
            tuple(rng.randint(-4, 4) for _ in range(4 + i % 3)),
            tuple(rng.randint(0, 3) for _ in range(4)),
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
            + " Write only Python def bucket(r,p): returning one small integer label for a history. r is a nonempty list of negative (better) and positive (worse) ranks of trials. p has 4 integer candidate IDs for the 4 actions. Equality of IDs means identical physical choice. Use comparisons, if, min, max, len, sum, indexing. No imports, floats or loops. Compress histories. Avoid these previous answers: "
            + json.dumps(log[-2:], sort_keys=True)
        )
        reply = v.request(
            LIVE if live else None,
            bank,
            "bucket" + str(i),
            prompt,
            46892 + i,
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
        print("SPLIT46", i, item, flush=True)
    put(HERE / "sources.json", bank)
    put(HERE / "proposals.json", dict(programs=programs, log=log))


if __name__ == "__main__":
    live = len(sys.argv) > 1
    consult(live)
    build(live)
