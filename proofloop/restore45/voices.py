"""Ask the archived council about exposure and restoration. Interpret restricted source only."""

from ..reopen44 import check as b
from ..recall44 import create as old
from pathlib import Path
from unittest.mock import patch
from functools import lru_cache
import itertools, sys, random, json, math, os
from collections import Counter
import numpy as np

v = b.v
HERE = Path(__file__).parent
SRC = HERE.parent
LIVE = old.LIVE.parent / "restore-v45"
read, put, digest = v.read, v.put, v.digest
FACTS = "On 512 paid searches the gate used only two of 52 opportunities. On 31 of them every previously successful alternative required temporarily suppressing a trial better than a saved checkpoint. Suppressing everything usually hurts. A physical result is never lost or refunded. Over the last five queries we can hide earlier good trials independently in point generation and in ranking, and bring them back."


def consult(live):
    def local(path):
        return read(
            Path("state/audit/remote45/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    p = v.v36ask.advice.prior
    qs = [
        "Design one matched counterexample that distinguishes a bad search anchor from a misleading training example.",
        "Propose a temporal trigger to restore a previously hidden successful trial.",
        "How could a search policy seem to benefit from restoration without using fresh evidence? Give a negative control.",
    ]
    with patch.multiple(
        p, ROOT32=HERE, LIVE=LIVE, FACTS=FACTS, QUESTIONS=qs, read=local
    ):
        p.adviser(live)


@lru_cache(None)
def compile_code(code):
    return old.compiler["decode"](code, "access")


@lru_cache(80000)
def invoke(code, r, p):
    a = old.compiler["interpret"](compile_code(code), list(r), list(p))
    if type(a) not in (int, bool) or a not in range(4):
        raise ValueError("mode")
    return int(a)


def propose(live):
    answers = read(HERE / "advice.json")
    rng = random.Random(450107)
    tests = []
    for t in range(5):
        for i in range(55):
            tests.append(
                (
                    tuple(rng.randrange(-3, 4) for _ in range(4 + i % 3)),
                    tuple(rng.randrange(-3, 4) for _ in range(t)),
                )
            )
    bank = {} if live else read(HERE / "sources.json")
    accepted = []
    log = []
    for i in range(6):
        prompt = (
            FACTS
            + " "
            + answers["critic" + str(i % 3)]["answer"][:155]
            + " Return only def access(r,p): returning one integer 0 to expose to both, 1 hide from ranking only, 2 hide from generation only, 3 hide from both. r is a nonempty list of signed loss ranks relative to the checkpoint, negative is better. p is the list of signed loss ranks of later paid probes versus the best at query 49, initially empty. May use len, min, max, sum, comparisons, if, list comprehensions. No enumerate or division. Invent a different rule from these: "
            + json.dumps(log[-2:], sort_keys=True)
        )
        reply = v.request(
            LIVE if live else None,
            bank,
            "access" + str(i),
            prompt,
            45609 + i,
            178,
            0.28 + i * 0.092,
        )
        code = "\n".join(
            t for t in reply.splitlines() if not t.strip().startswith("```")
        ).strip()
        try:
            modes = [invoke(code, r, p) for r, p in tests]
            h = digest(modes)
            if h in [x["sha"] for x in accepted]:
                raise ValueError("same behavior")
            accepted.append(dict(sha=h, code=code))
            item = dict(code=code, hist=[modes.count(m) for m in range(4)])
        except Exception as e:
            item = dict(rejected=code[:160], why=str(e)[:80])
        log.append(item)
        print("ACCESS", i, item, flush=True)
    put(HERE / "sources.json", bank)
    put(HERE / "policies.json", dict(programs=accepted, log=log, tests=len(tests)))


if __name__ == "__main__":
    live = len(sys.argv) > 1
    consult(live)
    propose(live)
