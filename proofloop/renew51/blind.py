"""Confirm the selected router. Keep the exception tree as a secondary counterfactual."""

from .challenge import *
from .. import reserve51 as panel


def seal():
    prior = t.read(t.HOME / "seal.json")
    assert prior == t.f.hashes([r.ROOT / x for x in prior])
    files = list(HOME.glob("*.py")) + [
        HOME / f for f in ("plan.md", "models.json", "candidates.json")
    ]
    files.extend(
        [
            t.HOME / "seal.json",
            r.ROOT / "review51.py",
            r.ROOT / "reserve51.py",
            r.ROOT / "reserve51.md",
        ]
    )
    files.extend(t.HOME / f"{tag}{i}.json" for tag in r.TAGS for i in range(2))
    return t.f.hashes(files)


def job(pair):
    t.collect(panel, HOME, "RENEW51", pair, 6)


if __name__ == "__main__":
    t.f.launch(panel, HOME, seal, job)
