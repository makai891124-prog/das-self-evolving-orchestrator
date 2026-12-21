"""Reconstruct published failures, including the original causal timing."""

from ..speed35 import check35
from ..predict35 import *
from ..behavior import ask as advice
from dataclasses import dataclass

BASE = ROOT
HERE = Path(__file__).parent
LIVE36 = Path("../local-model-receipts/scope-v36")


def verify():
    if check35() != read(BASE.parent / "speedseal35.json"):
        raise ValueError("v35 seal")


def select():
    chosen = {}
    for tag in TAGS:
        for name, rec in read(BASE / ("words_" + tag + ".json")).items():
            for loc, trial in rec["counterexamples"]:
                if len(trial["prefix"]) == 3:
                    key = tuple([tag, int(name[0]), "random" in name, *loc])
                    chosen[key] = trial
    if len(chosen) != 23:
        raise ValueError(len(chosen))
    return chosen


def history(cache):
    required = select()
    rule = read(BASE / "skip.json")["global"]["rule"]
    needed = {
        tuple(loc)
        for tag in TAGS
        for loc in read(BASE / ("skip_" + tag + ".json"))["global"]["false"]
    }
    for tag in TAGS:
        for z, loc, inputs in collect(tag, cache, False):
            if decide(rule, z):
                yield loc, inputs, (
                    "pass_bad" if tuple(loc) in needed else "pass_ok"
                ), None
    for tag in TAGS:
        for batch, off in product([4, 5], [False, True]):
            if not any(key[:3] == (tag, batch, off) for key in required):
                continue
            for family, u, h, groups, _ in new(tag, batch, off, cache):
                if not any(key[:5] == (tag, batch, off, family, u) for key in required):
                    continue
                f = policies()[0]
                p = play(f, h, None, 0, True)[0]
                for j, k, r, a, b, _ in boundaries(f, p, groups[0], groups[1][1]):
                    loc = [tag, batch, off, family, u, j, k]
                    if tuple(loc) in required:
                        yield loc, (f, r, *next(cases(a, b)), None), "late", required[
                            tuple(loc)
                        ]


def recover(cache):
    verify()
    result = []
    for loc, inputs, kind, target in history(cache):
        w = witness(*inputs)
        diff = encode(w)
        counter = None
        if not diff:
            stats, counter = exhaustive(w)
        if kind == "late" and (diff or counter != target):
            raise ValueError(loc)
        if kind != "late" and bool(diff or counter) != (kind == "pass_bad"):
            raise ValueError(loc)
        result.append(
            dict(
                loc=loc, kind=kind, first=diff, counter=counter, remaining=3 - w["pos"]
            )
        )
    counts = Counter(row["kind"] for row in result)
    if counts != dict(pass_ok=7, pass_bad=6, late=23):
        raise ValueError(counts)
    print(counts)
    put(HERE / "replay.json", result)


if __name__ == "__main__":
    recover(Path(sys.argv[1]))
