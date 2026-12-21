"""Fresh cross-source check after the first v18 failure analysis."""

import io, csv, time, json, sys
from pathlib import Path
from urllib.request import urlopen
from urllib.error import URLError
from hashlib import sha256
import numpy as np
from .eligibility.blind import seal, read, put, PAST, block, report, HERE

REV = "71e2436a092d714350de0fc409ca8a8714e7e78f"
COLUMNS = {
    "car_crashes": "speeding alcohol not_distracted no_previous ins_premium ins_losses total",
    "penguins": "bill_length_mm bill_depth_mm flipper_length_mm body_mass_g",
    "tips": "total_bill size tip",
    "diamonds": "carat depth table x y z price",
    "taxis": "passengers distance fare tolls tip",
    "planets": "number orbital_period year mass distance",
}


def acquire(folder, key, pin):
    path = folder / (key + ".csv")
    if not path.exists():
        for i in range(4):
            try:
                with urlopen(
                    "https://raw.githubusercontent.com/mwaskom/seaborn-data/"
                    + REV
                    + "/"
                    + path.name,
                    timeout=60,
                ) as h:
                    raw = h.read(16000001)
                break
            except (TimeoutError, URLError):
                if i == 3:
                    raise
                time.sleep(2 + i)
        if len(raw) > 16000000 or pin and sha256(raw).hexdigest() != pin:
            raise ValueError("data drift")
        with path.open("xb") as w:
            w.write(raw)
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if pin and digest != pin:
        raise ValueError("bad cache")
    cols = COLUMNS[key].split()
    rows = [
        [r[c] for c in cols] for r in csv.DictReader(io.StringIO(raw.decode("utf-8")))
    ]
    data = np.asarray(
        [row for row in rows if all(v not in ("", "NA", "NaN") for v in row)],
        dtype=float,
    )
    if len(data) < 26 or not np.isfinite(data).all():
        raise ValueError("schema")
    return (data[:, :-1], data[:, -1]), digest


def digest():
    if seal() != read(HERE / "lock.json"):
        raise ValueError("changed first phase")
    deps = [
        HERE / (k + ".json") for k in ("r", "p", "revisions", "forecast", "lock")
    ] + [HERE.parent / f for f in ("eligibility_review.py", "eligibility_confirm.py")]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest() for p in deps
    }


def check(folder):
    if digest() != read(HERE / "final_lock.json"):
        raise ValueError("changed prospective protocol")
    folder.mkdir(exist_ok=True, parents=True)
    dest = HERE / "final.json"
    pins = read(dest)["pins"] if dest.exists() else {}
    prior = read(HERE / "forecast.json")
    tables = {}
    hashes = {}
    sizes = {}
    for j, key in enumerate(COLUMNS):
        data, hashes[key] = acquire(folder, key, pins.get(key))
        sizes[key] = list(data[0].shape)
        tables[key] = block(data, 64, 18819200 + j * 100, read(PAST / "trained.json"))
        print(key, sizes[key], flush=True)
    blob = json.dumps(tables, separators=(",", ":"), sort_keys=True).encode()
    (folder / "third-data.json").write_bytes(blob)
    result = report(tables)
    verdict = {k: [0, 0, 0, 0] for k in prior["scores"]}
    for p in prior["predictions"]:
        g = result["tests"][p["row"]]["effects"][p["control"]]["gain"]
        for k, affirm in p["decisions"].items():
            v = verdict[k]
            if affirm:
                v[0] += 1 if sum(g) > 0 else -1
                v[1 if sum(g) > 0 else 2] += 1
            else:
                v[3] += 1
    put(
        dest,
        dict(
            pins=hashes,
            sizes=sizes,
            digest=sha256(blob).hexdigest(),
            verdict=verdict,
            **result
        ),
    )
    print(verdict)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "final_lock.json", digest())
    else:
        check(Path(sys.argv[1]))
