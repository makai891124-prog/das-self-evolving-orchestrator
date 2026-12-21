"""One input-only compatibility fix for 14 missing covariates, no dropped jobs."""

from .horizon_confirm import confirm, b
from unittest.mock import patch
from pathlib import Path
import sys

standard = b.acquire
KEY = "auto_insurance_price"
PIN = "244c05ca33384bcdd519ff88fad036ae7140a5438b76a8248401cdc065582ac7"


def compatible(name, folder, pin):
    if name != KEY:
        return standard(name, folder, pin)
    if pin and pin != PIN:
        raise ValueError("insurance input")
    try:
        return standard(name, folder, PIN)
    except ValueError:
        pass
    path = folder / (KEY + ".tsv.gz")
    if b.sha256(path.read_bytes()).hexdigest() != PIN:
        raise ValueError("insurance pin")
    with b.gzip.open(path) as h:
        if h.readline().strip().split(b"\t")[-1] != b"target":
            raise ValueError("insurance label")
        data = b.np.genfromtxt(h, delimiter="\t")
    if data.shape != (201, 24) or not b.np.isfinite(data[:, -1]).all():
        raise ValueError("insurance shape")
    x = data[:, :-1]
    m = b.np.isnan(x)
    if int(m.sum()) != 14:
        raise ValueError("insurance missingness")
    for i in range(x.shape[1]):
        if m[:, i].any():
            x[m[:, i], i] = b.np.median(x[~m[:, i], i])
    if not b.np.isfinite(x).all():
        raise ValueError("insurance features")
    return (x, data[:, -1]), PIN


if __name__ == "__main__":
    with patch.object(b, "acquire", compatible):
        confirm(Path(sys.argv[1]))
