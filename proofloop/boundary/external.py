"""Third-party source readers. Fix objectives and omissions before scoring."""

import csv, gzip, io, time
from urllib.request import urlopen
from urllib.error import URLError
from zipfile import ZipFile
from hashlib import sha256
import numpy as np
from ..observe.tables import REV

SMALL = {
    "fruitohms": ("DAAG", 128, [1, 2]),
    "Rubber": ("MASS", 30, [1, 2, 3]),
    "hills": ("MASS", 35, [1, 2, 3]),
    "topo": ("MASS", 52, [1, 2, 3]),
    "mammals": ("MASS", 62, [1, 2]),
    "whiteside": ("MASS", 56, [2, 3]),
}
LARGE = {
    "seoul": ("560/seoul+bike+sharing+demand.zip", "seoulbikedata.csv", 8760),
    "metro": (
        "492/metro+interstate+traffic+volume.zip",
        "metro_interstate_traffic_volume.csv.gz",
        48204,
    ),
    "super": ("464/superconductivty+data.zip", "train.csv", 21263),
    "news": ("332/online+news+popularity.zip", "onlinenewspopularity.csv", 39644),
    "beijing": (
        "381/beijing+pm2+5+data.zip",
        "prsa_data_2010.1.1-2014.12.31.csv",
        43824,
    ),
    "air": ("360/air+quality.zip", "airqualityuci.csv", 9358),
}


def acquire(key, folder, pin):
    if key in SMALL:
        package, n, cols = SMALL[key]
        url = (
            "https://raw.githubusercontent.com/vincentarelbundock/Rdatasets/"
            + REV
            + "/csv/"
            + package
            + "/"
            + key
            + ".csv"
        )
    else:
        slug, name, n = LARGE[key]
        url = "https://archive.ics.uci.edu/static/public/" + slug
    path = folder / (key + (".csv" if key in SMALL else ".zip"))
    if not path.exists():
        for i in range(4):
            try:
                with urlopen(url, timeout=60) as h:
                    blob = h.read(32000001)
                break
            except (URLError, TimeoutError):
                if i == 3:
                    raise
                time.sleep(i + 2)
        if len(blob) > 32000000 or (pin and sha256(blob).hexdigest() != pin):
            raise ValueError("changed input")
        with path.open("xb") as h:
            h.write(blob)
    blob = path.read_bytes()
    digest = sha256(blob).hexdigest()
    if pin and pin != digest:
        raise ValueError("changed input")
    if key in SMALL:
        records = list(csv.reader(io.StringIO(blob.decode("utf-8"))))[1:]
        rows = [[r[j] for j in cols] for r in records]
    else:
        with ZipFile(io.BytesIO(blob)) as z:
            (p,) = [
                p
                for p in z.infolist()
                if p.filename.lower().split("/")[-1] == name and p.file_size <= 64000000
            ]
            body = z.read(p)
        if name.endswith(".gz"):
            with gzip.GzipFile(fileobj=io.BytesIO(body)) as f:
                body = f.read(64000001)
        if len(body) > 64000000:
            raise ValueError("file too large")
        if key in ("super", "news"):
            rows = np.loadtxt(
                io.BytesIO(body),
                skiprows=1,
                delimiter=",",
                usecols=range(2, 61) if key == "news" else None,
            )
        else:
            table = csv.reader(
                io.StringIO(body.decode("latin1")),
                delimiter=";" if key == "air" else ",",
            )
            next(table)
            records = [r for r in table if r and r[0]]
            if key == "air":
                rows = [
                    [
                        v.replace(",", ".")
                        for v in [r[i] for i in [3, 6, 8, 10, 11, 12, 13, 14, 2]]
                    ]
                    for r in records
                ]
            elif key == "beijing":
                rows = [
                    [r[i] for i in [1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 5]]
                    for r in records
                ]
            elif key == "metro":
                rows = [r[1:5] + [r[7][11:13], r[8]] for r in records]
            elif key == "seoul":
                rows = [r[2:11] + [r[1]] for r in records]
    if key != "air" and len(rows) != n:
        raise ValueError("row count " + key)
    if key == "air" and abs(len(rows) - n) > 1:
        raise ValueError("air schema")
    if key == "beijing":
        rows = [r for r in rows if "NA" not in r]
    data = np.asarray(rows, dtype=float)
    if key == "air":
        data = data[(data != -200).all(axis=1)]
    if len(data) < 26 or not np.isfinite(data).all() or data.shape[1] < 2:
        raise ValueError("bad schema")
    return (data[:, :-1], data[:, -1]), digest
