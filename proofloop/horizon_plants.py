"""Resolve a case collision in the R mirror, without changing the frozen trial.

The directory lists CO2 (grass uptake, 84) and co2 (time series, 468).
At the nominal revision the capitalized path serves the latter. Populate
a fresh cache from the latest earlier matching revision, then run unchanged.
"""

import sys
from pathlib import Path
from unittest.mock import patch
from .horizon.blind import R20, external, execute

REV = "cc03c29690889dbe83089f5206e2422db8c3f71f"
PIN = "0c16fc00f276b0981a0d9f8800de62524acda32f66d7a0f7b96e0806c04a7b29"


def plants(cache):
    cache.mkdir(exist_ok=True, parents=True)
    with patch.dict(external.SMALL, R20), patch.object(external, "REV", REV):
        external.acquire("CO2", cache, PIN)
    if (cache / "CO2.csv").read_bytes().splitlines()[0] != (
        b"rownames,Plant,Type,Treatment,conc,uptake"
    ):
        raise ValueError("expected plant uptake data")
    execute("r", cache)


if __name__ == "__main__":
    plants(Path(sys.argv[1]))
