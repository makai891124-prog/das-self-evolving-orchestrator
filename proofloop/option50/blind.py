"""Freeze additional roll-forward candidates after the first panel."""

from .train import *
from .. import reserve50 as panel
import sys


def seal():
    # Check parent integrity without replaying its training problem during scoring.
    before = f.read(f.HERE / "seal.json")
    assert before == f.hashes([f.b.SRC / name for name in before])
    files = list(HOME.glob("*.py")) + [
        HOME / "models.json",
        HOME / "plan.md",
        f.HERE / "seal.json",
    ]
    files.extend(f.b.SRC / x for x in ("reserve50.py", "reserve50.md", "review50.py"))
    files.extend(f.HERE / f"{tag}{i}.json" for tag in r.TAGS for i in range(2))
    return f.hashes(files)


def choose(model, signals, points):
    out = f.choose(model, signals, points)
    out["v50"] = out["router"]
    x = features(signals, f.alias(points))
    rule = model["selected"]["rule"]
    chosen = decide(rule, x)
    out.update(
        router=chosen,
        capture=decide(model["capture"]["rule"], x),
        reverse=0 if chosen else rule[3],
        mask=2 if chosen else 0,
        full=3 if chosen else 0,
        swap=7 if chosen else 0,
    )
    return out


def job(pair):
    f.collect(panel, HOME, pair, "OPTION50", choose)


if __name__ == "__main__":
    f.launch(panel, HOME, seal, job)
