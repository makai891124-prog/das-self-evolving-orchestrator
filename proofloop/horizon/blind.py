"""Frozen prospective evaluation. Never invoke generation from a blind test."""

from .settle import *
from .delay import sweep
from ..consequence.unseen import external, tables, without_tools, replay, patch
import gzip, io, numpy as np
from ..consequence_confirm import seal as previous_seal

R20 = {
    "bigcity": ("boot", 49, [1, 2]),
    "nuclear": ("boot", 32, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1]),
    "Melanoma": ("MASS", 205, [2, 3, 4, 5, 6, 7, 1]),
    "CO2": ("datasets", 84, [4, 5]),
    "motors": ("MASS", 40, [3, 1]),
    "polar": ("boot", 50, [1, 2]),
}
P20 = {
    "1089_USCrime": 47,
    "294_satellite_image": 6435,
    "527_analcatdata_election2000": 67,
    "659_sleuth_ex1714": 47,
    "687_sleuth_ex1605": 62,
    "706_sleuth_case1202": 93,
}
D20 = {
    "strogatz_predprey1": 400,
    "first_principles_ideal_gas": 30,
    "first_principles_supernovae_zg": 243,
    "nikuradse_1": 362,
    "first_principles_planck": 100,
    "strogatz_vdp1": 400,
}


def acquire(k, cache, pin):
    if k in R20:
        return external.acquire(k, cache, pin)
    try:
        return tables.load(k, cache, pin)
    except ValueError as exc:
        if str(exc) != "schema":
            raise
    blob = (cache / (k + ".tsv.gz")).read_bytes()
    digest = sha256(blob).hexdigest()
    if pin and digest != pin:
        raise ValueError("changed input")
    with gzip.GzipFile(fileobj=io.BytesIO(blob)) as stream:
        raw = stream.read(32000001)
    if len(raw) > 32000000:
        raise ValueError("size")
    head = raw.splitlines()[0].split(b"\t")
    if head.count(b"target") != 1:
        raise ValueError("target")
    data = np.loadtxt(io.BytesIO(raw), skiprows=1, delimiter="\t")
    n = head.index(b"target")
    if not np.isfinite(data).all() or data.shape != (tables.P[k], len(head)):
        raise ValueError("shape")
    return (np.delete(data, n, axis=1), data[:, n]), digest


def seal():
    if previous_seal() != read(PREVIOUS / "confirmation_lock.json"):
        raise ValueError("prior freeze drift")
    files = (
        list(ROOT.glob("*.py"))
        + [
            ROOT / (k + ".json")
            for k in "generation origins fit changes revised audit".split()
        ]
        + [PREVIOUS / "confirmation.json", PREVIOUS / "revision.json"]
    )
    return {
        p.relative_to(ROOT.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def fixed(group, job, off, cap, k=0):
    events = [b[k] for t in bank(group, job, off, cap) for b in t]
    return {
        name: sum(getattr(e, name) for e in events)
        for name in ["loss", "cycles", "tools", "calls"]
    }


def prior(group, job, off, cap):
    # Original paid half-table adjustment. Under CPU ceilings only purchased advances count.
    k, ctrl, _ = read(PREVIOUS / "revision.json")["schedule"]["off" if off else "on"][
        job
    ]
    if ctrl not in ("5", "hold"):
        raise ValueError("revision")
    events = []
    for table in bank(group, job, off, cap):
        pilot = [b[k] for b in table[:4]]
        x = sum(e.x for e in pilot)
        y = sum(e.y for e in pilot)
        u = k if ctrl == "hold" else (6 if x > y else 0 if y > x else 3)
        events.extend(pilot + [b[u] for b in table[4:]])
    return sum(e.loss for e in events)


def compare(group, off, cap):
    audit = read(ROOT / "audit.json")
    (_, s, k, l), _ = programs()
    result = {}
    for job in (14, 23):
        tables_ = bank(group, job, off, cap)
        rows = [record(r, s, k, l) for r in routes(tables_)]
        reverse = [record(r, s, k, l) for r in routes(tables_, -1)]
        if off and any(v["receipt"]["tools"] for v in rows + reverse):
            raise ValueError("withdrawal")
        if not cap and any(v["receipt"]["calls"] != 384 * 6 for v in rows + reverse):
            raise ValueError("calls")
        result[str(job)] = dict(
            paths=[compact(v) for v in rows],
            audit=certify(rows, audit),
            reverse=[compact(v) for v in reverse],
            reverse_audit=certify(reverse, audit),
            base=fixed(group, job, off, cap),
            hold=fixed(group, job, off, cap, k),
            previous=prior(group, job, off, cap),
        )
    return result


def challenge(group, audit):
    _, proposals = programs()
    rows = [record(r, *p) for r in streams(group) for p in proposals]
    result = certify(rows, audit)
    summary = [compact(r) for r in rows]
    # No end-of-tape declaration is counted as a forecast.
    wrong = []
    for t in range(len(rows[0]["prefix"]) - 1):
        wrong.append(
            sum(tuple(r["prefix"][t][k] for k in TARGETS) != truth(r) for r in rows)
        )
    result.update(
        n=len(rows),
        wrong_by_fixed_horizon=wrong,
        reversal=sum(r["reversal"] for r in summary),
        late=sum(r["late_gain"] for r in summary),
        unresolved=sum(r["censored"] for r in summary),
        archived_late=[(i, r) for i, r in enumerate(summary) if r["late_gain"]],
    )
    return result


def execute(tag, cache):
    if seal() != read(ROOT / "lock.json"):
        raise ValueError("freeze drift")
    cache.mkdir(exist_ok=True, parents=True)
    path = ROOT / (tag + ".json")
    known = read(path) if path.exists() else {}
    sources = {}
    timing = {}
    groups = [{}, {}]
    names, seed = {"r": (R20, 20122710), "p": (P20, 20278770), "d": (D20, 20385103)}[
        tag
    ]
    with patch.dict(external.SMALL, R20), patch.dict(tables.P, {**P20, **D20}):
        for i, name in enumerate(names):
            data, pin = acquire(
                name, cache, known.get("sources", {}).get(name, {}).get("sha")
            )
            if np.ptp(data[1]) == 0:
                raise ValueError("constant target")
            no_tools = without_tools(data, seed + 100 * i)
            full, actual = replay(data, seed + 100 * i)
            if no_tools != [[a, b, {k: w[k] for k in LOCAL}] for a, b, w in full]:
                raise ValueError("isolated replay")
            sources[name] = dict(
                sha=pin,
                shape=list(data[0].shape),
                trace=hash_of(full),
                local=hash_of(no_tools),
            )
            if known and sources[name] != known["sources"][name]:
                raise ValueError("changed paths")
            timing[name] = known.get("telemetry", {}).get(name, actual)
            for group, rows in zip(groups, [full, no_tools]):
                group[name] = dict(rows=rows, telemetry=timing[name])
            (cache / (name + ".json")).write_text(
                json.dumps(dict(rows=full, telemetry=actual))
            )
            print(name, sources[name]["shape"], actual["cpu_ns"] // 1000000, flush=True)
    outcomes = {}
    for cap in (False, True):
        block = {
            mode: compare(groups[m], bool(m), cap)
            for m, mode in enumerate(["on", "off"])
        }
        block["fixed"] = {
            j: fixed(groups[0], j, False, cap)
            for j in ("random", "knn", "own", "both", "field4", "field0")
        }
        outcomes["work" if cap else "calls"] = block
    put(
        path,
        dict(
            sources=sources,
            telemetry=timing,
            tests=outcomes,
            accounting=challenge(groups[0], read(ROOT / "audit.json")),
            donors=sweep(groups[0]),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT / "lock.json", seal())
    else:
        execute(sys.argv[1], Path(sys.argv[2]))
