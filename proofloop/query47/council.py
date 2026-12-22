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
LIVE = teacher.LIVE.parent / "query-v47"
FACTS = "Timing of hiding recent improvements matters in 43 comparisons. A one bit rule fails in 22, its best relabeling still misses 21. A paid probe costs one of only five remaining queries. We want to distinguish the incremental value of its response from just keeping the sampled point."


def consult(live):
    def local(path):
        return read(
            Path("state/audit/remote47/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    qs = [
        "What response of a paid probe would justify reversing an earlier choice?",
        "Suggest a matched test that would falsify the value of buying information.",
        "What comparison between a purchased trial and historical ranks might generalize?",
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
    rng = random.Random(4709)
    tests = [
        (
            tuple(rng.randint(-4, 4) for _ in range(4 + i % 3)),
            tuple(rng.randint(-6, 6) for _ in range(4)),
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
            + " Write only Python def bucket(r,p): returning one small integer label for a history. r is a nonempty list of negative (better) and positive (worse) ranks of trials. p is four integer ranks for a NEW observation: p[0] signed probe rank using the same reference as r, p[1] difference p[0]-min(r), p[2] difference p[0]-r[-1], p[3] number of r strictly better than probe. Use p in the returned value. Use comparisons, if, min, max, len, sum, indexing. No imports, floats or loops. Compress histories. Avoid these previous answers: "
            + json.dumps(log[-2:], sort_keys=True)
        )
        reply = v.request(
            LIVE if live else None,
            bank,
            "bucket" + str(i),
            prompt,
            47892 + i,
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
        print("EVIDENCE47", i, item, flush=True)
    put(HERE / "sources.json", bank)
    put(HERE / "proposals.json", dict(programs=programs, log=log))


if __name__ == "__main__":
    live = len(sys.argv) > 1
    consult(live)
    build(live)
