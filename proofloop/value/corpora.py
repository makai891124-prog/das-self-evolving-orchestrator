"""New third-party tables. Features and objective are specified before the search."""

import csv, io, time
from hashlib import sha256
from urllib.request import urlopen
from zipfile import ZipFile
from urllib.error import URLError
import numpy as np

BASE = "https://archive.ics.uci.edu/static/public/"
SOURCES = {
    "mpg": ("9/auto+mpg.zip", "auto-mpg.data", 392),
    "abalone": ("1/abalone.zip", "abalone.data", 4177),
    "fires": ("162/forest+fires.zip", "forestfires.csv", 517),
    "bike": ("275/bike+sharing+dataset.zip", "day.csv", 731),
    "appliances": (
        "374/appliances+energy+prediction.zip",
        "energydata_complete.csv",
        19735,
    ),
    "servo": ("87/servo.zip", "servo.data", 167),
}


def load(name, folder, pin):
    url, filename, count = SOURCES[name]
    path = folder / (name + ".zip")
    if not path.exists():
        for i in range(3):
            try:
                with urlopen(BASE + url, timeout=45) as reply:
                    data = reply.read(16000001)
                break
            except (URLError, TimeoutError):
                if i == 2:
                    raise
                time.sleep(2 + i)
        if len(data) > 16000000 or (pin and sha256(data).hexdigest() != pin):
            raise ValueError("archive mismatch")
        with path.open("xb") as f:
            f.write(data)
    digest = sha256(path.read_bytes()).hexdigest()
    if pin and pin != digest:
        raise ValueError("archive changed")
    with ZipFile(path) as z:
        (item,) = [
            p
            for p in z.infolist()
            if p.filename.split("/")[-1].lower() == filename.lower()
            and p.file_size < 16000000
        ]
        body = z.read(item).decode("latin1")
    rows = list(csv.reader(io.StringIO(body)))
    if name == "mpg":
        cols = [r.split()[:8] for r in body.splitlines() if r.strip()]
        data = [r[1:] + r[:1] for r in cols if "?" not in r]
    elif name == "fires":
        data = [r[:2] + r[4:] for r in rows[1:] if r]
    elif name == "abalone":
        data = [r[1:] for r in rows if r]
    elif name == "bike":
        if rows[0][-3:] != ["casual", "registered", "cnt"]:
            raise ValueError("possible leakage")
        data = [r[2:-3] + r[-1:] for r in rows[1:] if r]
    elif name == "appliances":
        if rows[0][1] != "Appliances":
            raise ValueError("schema")
        data = [r[2:-2] + r[1:2] for r in rows[1:] if r]
    elif name == "servo":
        data = [[ord(k) for k in r[:2]] + r[2:] for r in rows if r]
    else:
        raise KeyError(name)
    a = np.array(data, dtype=float)
    if len(a) != count or not np.isfinite(a).all():
        raise ValueError("schema " + name)
    return (a[:, :-1], a[:, -1]), digest
