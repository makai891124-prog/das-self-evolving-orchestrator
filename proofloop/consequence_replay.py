"""Handle one PMLB archive whose named target precedes its feature columns.

The protocol, dataset name, raw-byte digest, seed and outcome are unchanged.
Only the file reader is extended. Fail closed on all other differences.
"""

import gzip, io, sys
from pathlib import Path
from hashlib import sha256
from unittest.mock import patch
import numpy as np
from .consequence_confirm import tables, execute, P4

standard = tables.load


def load_named(key, folder, pin):
    try:
        return standard(key, folder, pin)
    except ValueError as e:
        if key != "strogatz_glider1" or str(e) != "schema":
            raise
    path = folder / (key + ".tsv.gz")
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if pin and digest != pin:
        raise ValueError("pin mismatch")
    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as h:
        decoded = h.read(32000001)
    if len(decoded) > 32000000 or decoded.splitlines()[0].split(b"\t") != [
        b"target",
        b"x",
        b"y",
    ]:
        raise ValueError("unexpected columns")
    a = np.loadtxt(io.BytesIO(decoded), skiprows=1, delimiter="\t")
    if a.shape != (P4[key], 3) or not np.isfinite(a).all():
        raise ValueError("table drift")
    return (a[:, 1:], a[:, 0]), digest


if __name__ == "__main__":
    with patch.object(tables, "load", load_named):
        execute(Path(sys.argv[1]))
