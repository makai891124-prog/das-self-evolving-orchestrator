"""Lock the review before touching the third collection."""

import sys, gzip, io, time, json
from pathlib import Path
from urllib.request import urlopen
from urllib.error import URLError
from hashlib import sha256
import numpy as np
from .boundary.experiment import lock, block, read, put, HERE
from .boundary.assess import metrics, gate
from .observe.tables import PMLB

SOURCES = {
    "1028_SWD": 1000,
    "344_mv": 40768,
    "4544_GeographicalOriginalofMusic": 1059,
    "485_analcatdata_vehicle": 48,
    "547_no2": 500,
    "564_fried": 40768,
}


def seal():
    if lock() != read(HERE / "lock.json"):
        raise ValueError("changed first run")
    files = [
        HERE / (name + ".json")
        for name in ("lock", "small", "large", "rates", "second")
    ] + [
        HERE.parent / name
        for name in ["transfer_rate.py", "reconsider.py", "boundary_confirmation.py"]
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in files
    }


def data(folder, name, pin):
    p = folder / (name + ".tsv.gz")
    if not p.exists():
        for i in range(4):
            try:
                url = (
                    "https://media.githubusercontent.com/media/EpistasisLab/pmlb/"
                    + PMLB
                    + "/datasets/"
                    + name
                    + "/"
                    + p.name
                )
                with urlopen(url, timeout=60) as h:
                    raw = h.read(12000001)
                break
            except (URLError, TimeoutError):
                if i == 3:
                    raise
                time.sleep(2 + i)
        if len(raw) > 12000000 or pin and sha256(raw).hexdigest() != pin:
            raise ValueError("changed payload")
        with p.open("xb") as h:
            h.write(raw)
    digest = sha256(p.read_bytes()).hexdigest()
    if pin and pin != digest:
        raise ValueError("changed archive")
    with gzip.open(p) as h:
        raw = h.read(32000001)
    if len(raw) > 32000000 or raw.splitlines()[0].split(b"\t")[-1] != b"target":
        raise ValueError("schema")
    a = np.loadtxt(io.BytesIO(raw), skiprows=1, delimiter="\t")
    if len(a) != SOURCES[name] or not np.isfinite(a).all():
        raise ValueError("table drift")
    return (a[:, :-1], a[:, -1]), digest


def revised(cfg, r, mode):
    arm = cfg[mode]
    return arm["leaves"][r["choices"][mode]] if arm["conditional"] else arm["default"]


def report(batches, cfg):
    effects = {}
    for mode in ["on", "off"]:
        for baseline in [mode, "own", "both", "knn", "field4"]:
            delta = []
            for rows in batches.values():
                delta.append(
                    sum(
                        r["curves"][r["choices"].get(baseline, baseline)][2]
                        - r["curves"][revised(cfg, r, mode)][2]
                        for r in rows
                    )
                )
            effects[mode + "-" + baseline] = dict(
                net=sum(delta), gains=delta, passed=gate(delta)
            )
    score = metrics(batches)
    tag = "adaptive" if cfg["continue_allocation"] else "equal"
    return dict(effects=effects, budget=tag, **score)


def evaluate(folder):
    if seal() != read(HERE / "second_lock.json"):
        raise ValueError("review drift")
    cfg = read(HERE / "second.json")
    spec = read(HERE / "trained.json")
    dest = HERE / "confirmation.json"
    pins = read(dest)["pins"] if dest.exists() else {}
    folder.mkdir(parents=True, exist_ok=True)
    batches = {}
    hashes = {}
    for k in SOURCES:
        table, hashes[k] = data(folder, k, pins.get(k))
        batches[k] = block(table, 64, 8177700, spec)
        print(k, len(batches[k]), flush=True)
    blob = json.dumps(batches, sort_keys=True, separators=(",", ":")).encode()
    (folder / "final-data.json").write_bytes(blob)
    put(dest, dict(pins=hashes, trace=sha256(blob).hexdigest(), **report(batches, cfg)))


if __name__ == "__main__":
    if sys.argv[1] == "--freeze":
        put(HERE / "second_lock.json", seal())
    else:
        evaluate(Path(sys.argv[1]))
