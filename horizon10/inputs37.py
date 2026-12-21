"""Offline numerical input for the v37 replay. Compare to the hash-checked upstream when available."""

from .trade import seed, sha256
from pathlib import Path
import sys

# Normalized symbols of just the two arrays used by shared.py, derived with trade.seed
# from https://users.monash.edu.au/~iwanless/data/MOLS/neartripleMOLS10.txt
A = "0123456789296573810436749815201548279063579160243862873409514839015276840216739593508246177016593842"
B = "0123456789309426587115076342982860541937938601754274198023658752390614694172805342759831065638179420"


def normalized():
    a, b = (tuple(map(int, s)) for s in (A, B))
    assert (
        sha256(bytes(a + b)).hexdigest()
        == "538d82df12cbf31e8ff76f496927bc877e1dc5d95e9214c33a0d36019afaee16"
    )
    for s in (a, b):
        for k in range(10):
            assert len(set(s[k::10])) == len(set(s[k * 10 : k * 10 + 10])) == 10
    return a, b


if __name__ == "__main__":
    assert normalized() == seed(Path(sys.argv[1]))[:2]
