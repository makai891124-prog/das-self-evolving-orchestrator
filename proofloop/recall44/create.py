"""Collect and stress test proposed projections. Never execute generated source as Python."""

import numpy as np
import sklearn, ioh, networkx
from ..observe43 import blind as v
from pathlib import Path
import sys, json, itertools, random
from functools import lru_cache
from unittest.mock import patch

HERE = Path(__file__).parent
LIVE = v.TRACES.parent / "recall-v44"
SRC = HERE.parent
read, put, digest = v.read, v.put, v.digest
compiler = v.Tape.menu.__globals__["signal"].__globals__
FACTS = "Among 1120 search episodes, 222 had a middle action preserving every viable final controller and opening a new one. Only 14 chose such a middle action and only 5 used an added controller. Of 40 losses, 23 could not be repaired by any of the four remaining controllers at the last fork. All queries cost one, 54 total. Reversing a trial only changes which paid trials influence the generator. The real ledger, best point and consumed time cannot be reset."


def ask(live):
    p = v.v36ask.advice.prior

    def local(path):
        return read(
            Path("state/audit/remote44/assets.json")
            if path == Path("state/audit/remote32/assets.json")
            else path
        )

    qs = [
        "How might hiding a successful trial from later search help? Give a falsifiable hypothesis.",
        "Design a rule retaining a subset of recent trials from signed ranks relative to a checkpoint.",
        "Design a matched test distinguishing waiting for evidence and luck when releasing a checkpoint.",
    ]
    with patch.multiple(
        p, ROOT32=HERE, LIVE=LIVE, FACTS=FACTS, QUESTIONS=qs, read=local
    ):
        p.adviser(live)


@lru_cache(None)
def apply(code, r):
    f = compiler["decode"](code, "keep")
    z = compiler["interpret"](f, list(r))
    if (
        type(z) != list
        or len(z) != len(r)
        or not all(type(u) in (int, bool) and u in (0, 1) for u in z)
    ):
        raise ValueError("mask")
    return tuple(map(int, z))


def generate(live):
    critics = read(HERE / "advice.json")
    rng = random.Random(44205)
    tests = [r for i in range(1, 5) for r in itertools.product((-1, 0, 1), repeat=i)]
    tests.extend(
        tuple(rng.randint(-j, j) for i in range(j))
        for j in range(5, 13)
        for _ in range(25)
    )
    bank = {} if live else read(HERE / "sources.json")
    log = []
    accepted = []
    for i in range(7):
        text = critics[f"critic{i%3}"]["answer"][:145]
        prompt = (
            FACTS
            + " "
            + text
            + " Invent a different reversible search operation. Output ONLY def keep(r): returning a list of EXACTLY len(r) integers 0 or 1. Nonempty r is the time ordered list of signed ranks of paid trial losses relative to the original best loss. Negative is improvement. 1 keeps the trial for future search and 0 hides it. All inputs are integers. No enumeration, methods, imports, division, modulo, bit ops or attributes. Use list comprehensions. Prior results "
            + json.dumps(log[-2:], sort_keys=True)
        )
        reply = v.request(
            LIVE if live else None,
            bank,
            "mask" + str(i),
            prompt,
            44107 + i,
            160,
            0.35 + 0.08 * i,
        )
        src = "\n".join(
            t for t in reply.splitlines() if not t.strip().startswith("```")
        ).strip()
        try:
            values = [apply(src, r) for r in tests]
            discarded = sum(len(m) - sum(m) for m in values)
            if discarded == 0:
                raise ValueError("no changes")
            sig = digest(values)
            if sig in [j["sig"] for j in accepted]:
                raise ValueError("duplicate")
            accepted.append(dict(code=src, sig=sig, index=i))
            item = dict(code=src, hidden=discarded)
        except Exception as e:
            item = dict(rejected=src[:136], reason=str(e)[:90])
        log.append(item)
        print(i, item, flush=True)
    put(HERE / "sources.json", bank)
    put(HERE / "masks.json", dict(log=log, accepted=accepted, tests=len(tests)))


if __name__ == "__main__":
    live = len(sys.argv) > 1
    ask(live)
    generate(live)
