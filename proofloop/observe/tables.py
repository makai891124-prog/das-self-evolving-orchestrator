"""Read official R examples and independent PMLB regression tasks from immutable revisions."""

from urllib.request import urlopen
from urllib.error import URLError
from pathlib import Path
import csv, io, gzip, time
from hashlib import sha256
import numpy as np

REV = "1dcc2bf5f955cc1224a3e1307256e1fe86b68dae"
PMLB = "7c1f4bdc00136dc2e55c87fa6b8ba6e8af6d1a68"
R = {
    "trees": (31, [1, 2, 3]),
    "rock": (48, [1, 2, 3, 4]),
    "faithful": (272, [1, 2]),
    "quakes": (1000, [1, 2, 3, 4]),
    "cars": (50, [1, 2]),
    "airquality": (153, [2, 3, 4, 5, 6, 1]),
    "attenu": (182, [2, 4, 5]),
    "morley": (100, [1, 2, 3]),
}
P = {
    "1027_ESL": 488,
    "1030_ERA": 1000,
    "201_pol": 15000,
    "215_2dplanes": 40768,
    "229_pwLinear": 200,
    "529_pollen": 3848,
}


def load(key, folder, pin):
    is_r = key in R
    base = (
        "https://raw.githubusercontent.com/vincentarelbundock/Rdatasets/"
        + REV
        + "/csv/datasets/"
        if is_r
        else "https://media.githubusercontent.com/media/EpistasisLab/pmlb/"
        + PMLB
        + "/datasets/"
        + key
        + "/"
    )
    name = key + (".csv" if is_r else ".tsv.gz")
    p = folder / name
    if not p.exists():
        for attempt in range(4):
            try:
                with urlopen(base + name, timeout=50) as h:
                    blob = h.read(16000001)
                break
            except (URLError, TimeoutError):
                if attempt >= 3:
                    raise
                time.sleep(2 + attempt)
        if len(blob) > 16000000 or (pin and sha256(blob).hexdigest() != pin):
            raise ValueError("changed input")
        with p.open("xb") as f:
            f.write(blob)
    blob = p.read_bytes()
    sha = sha256(blob).hexdigest()
    if pin and sha != pin:
        raise ValueError("pin mismatch")
    if is_r:
        rows = list(csv.reader(io.StringIO(blob.decode("utf8"))))
        n, indices = R[key]
        if len(rows) != n + 1:
            raise ValueError("R schema")
        rows = [[r[j] for j in indices] for r in rows[1:]]
        data = np.asarray(
            [r for r in rows if not any(v in ("NA", "") for v in r)], dtype=float
        )
    else:
        with gzip.GzipFile(fileobj=io.BytesIO(blob)) as h:
            data = h.read(32000001)
        if len(data) > 32000000 or data.splitlines()[0].split(b"\t")[-1] != b"target":
            raise ValueError("schema")
        data = np.loadtxt(io.BytesIO(data), delimiter="\t", skiprows=1)
        if len(data) != P[key]:
            raise ValueError("PMLB count")
    if not np.isfinite(data).all() or len(data) < 26:
        raise ValueError("invalid data")
    return (data[:, :-1], data[:, -1]), sha
