"""New source readers. Lock code and policy before opening any raw test tables."""

from . import meter
from .meter import *
from ..boundary.experiment import isolated
from ..observe.trial import worker
from ..eligibility_confirm import digest as prior_lock
import csv, io, numpy as np
from urllib.request import urlopen
from urllib.error import URLError

R19 = {
    "Orange": ("datasets", 35, [2, 3]),
    "ChickWeight": ("datasets", 578, [2, 1]),
    "Theoph": ("datasets", 132, [2, 3, 4, 5]),
    "cats": ("MASS", 144, [2, 3]),
    "gilgais": ("MASS", 365, [1, 2, 3, 4, 5, 6, 7, 8, 9]),
    "mcycle": ("MASS", 133, [1, 2]),
}
P19 = {
    "1096_FacultySalaries": 50,
    "519_vinnie": 380,
    "523_analcatdata_neavote": 100,
    "663_rabe_266": 120,
    "695_chatfield_4": 235,
    "solar_flare": 1066,
}
S19 = ["engel", "grunfeld", "statecrime", "strikes", "randhie", "ccard"]
REV = "054a626210d919ebdd6296fa6b8d895f767bd544"


def stats(name, folder, pin):
    path = folder / (name + ".csv")
    if not path.exists():
        for i in range(4):
            try:
                with urlopen(
                    "https://raw.githubusercontent.com/statsmodels/statsmodels/"
                    + REV
                    + "/statsmodels/datasets/"
                    + name
                    + "/"
                    + path.name,
                    timeout=40,
                ) as h:
                    raw = h.read(9000001)
                break
            except (TimeoutError, URLError):
                if i == 3:
                    raise
                time.sleep(i + 2)
        if len(raw) > 9000000 or pin and sha256(raw).hexdigest() != pin:
            raise ValueError("input changed")
        with path.open("xb") as f:
            f.write(raw)
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if pin and digest != pin:
        raise ValueError("cache changed")
    rows = [r for r in csv.reader(io.StringIO(raw.decode("utf-8-sig"))) if r]
    header = rows[0]
    columns = []
    for i, col in enumerate(header):
        if not col.strip() or col.lower() in ("id", "obs", "index"):
            continue
        try:
            v = [float(r[i]) for r in rows[1:]]
        except (IndexError, ValueError):
            continue
        if len(set(v)) > 1 and np.isfinite(v).all():
            columns.append(v)
    d = np.array(columns).T
    if len(columns) < 2 or len(d) < 26:
        raise ValueError("insufficient numeric data " + name)
    # Engel is ordered by income and expenditure. Other tables use the first numerical outcome.
    target = 1 if name == "engel" else 0
    return (np.delete(d, target, axis=1), d[:, target]), digest


def without_tools(data, seed):
    spec = read(PAST / "trained.json")
    with isolated(spec["experiment"]["sources"]) as call, worker() as (original, _):

        def pick(k, x, y, q):
            if k == "own":
                return original(["final", x, y, q])
            if k not in LOCAL:
                raise ValueError("unexpected action")
            return call([int(k[5:])], x, y, q)[0]

        with patch.object(
            meter, "engine", return_value=(spec, None, pick)
        ), patch.object(
            meter, "observe", side_effect=lambda f, x, y: call("observe", x, y, [])
        ):
            return meter.replay(data, seed, local_only=True)[0]


def lock():
    if prior_lock() != read(OLD / "final_lock.json"):
        raise ValueError("v18 protocol drift")
    keys = "checks corrections drafts effects measurements policy recourse refunds trained".split()
    files = (
        list(HERE.glob("*.py"))
        + [HERE / (k + ".json") for k in keys]
        + [OLD / "final.json"]
    )
    return {
        p.relative_to(HERE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run_batch(tag, cache):
    if lock() != read(HERE / "lock.json"):
        raise ValueError("experiment changed")
    from .report import summary

    choices, fetch, seed = {
        "r": (R19, external.acquire, 19073020),
        "p": (P19, tables.load, 19156020),
        "s": (S19, stats, 19960001),
    }[tag]
    release = HERE / (tag + ".json")
    known = read(release) if release.exists() else {}
    cache.mkdir(exist_ok=True, parents=True)
    result = {}
    meta = {}
    clean = {}
    with patch.dict(external.SMALL, R19), patch.dict(tables.P, P19):
        for j, key in enumerate(choices):
            data, pin = fetch(
                key, cache, known.get("sources", {}).get(key, {}).get("sha")
            )
            sample = seed + 100 * j
            local = without_tools(data, sample)
            full, measurement = replay(data, sample)
            if local != [[a, b, {k: r[k] for k in LOCAL}] for a, b, r in full]:
                raise ValueError("tool withdrawal mismatch")
            if known and hash_of(full) != known["sources"][key]["trace"]:
                raise ValueError("trace mismatch " + key)
            meta[key] = dict(
                sha=pin,
                trace=hash_of(full),
                shape=list(data[0].shape),
                withdrawn=hash_of(local),
            )
            doc = dict(rows=full, telemetry=measurement, hash=hash_of(full))
            (cache / (key + ".json")).write_text(json.dumps(doc))
            result[key] = doc
            clean[key] = dict(rows=local)
            print(key, len(full), measurement["cpu_ns"] // 1000000, flush=True)
    # Measured on the original host. During CI use those immutable observations as inputs.
    telemetry = known.get("telemetry") or {k: v["telemetry"] for k, v in result.items()}
    put(
        release,
        dict(sources=meta, telemetry=telemetry, **summary(result, clean, telemetry)),
    )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "lock.json", lock())
    else:
        run_batch(sys.argv[1], Path(sys.argv[2]))
