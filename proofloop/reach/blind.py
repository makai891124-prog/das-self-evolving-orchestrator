"""Freeze actors, inferred monitors, sets, objectives and seeds before blind runs."""

from .transfer import *
from ..horizon import blind as previous
from ..consequence.unseen import REV as STATS
from hashlib import sha256
from urllib.request import urlopen
from urllib.error import URLError
from unittest.mock import patch
import csv, io, time, numpy as np

R = {
    "Duncan": ("carData", 45, -1),
    "amis": ("boot", 8437, 0),
    "snails": ("MASS", 96, -1),
    "Cars93": ("MASS", 93, 1),
    "immer": ("MASS", 30, -1),
    "Sitka": ("MASS", 395, 0),
}
P = {
    "strogatz_bacres1": 400,
    "strogatz_lv1": 400,
    "strogatz_barmag1": 400,
    "first_principles_newton": 30,
    "first_principles_hubble": 32,
    "first_principles_schechter": 27,
}
S = {
    "scotland": "scotvote",
    "heart": "heart",
    "star98": "star98",
    "danish_data": "data",
    "cancer": "cancer",
    "fair": "fair",
}


def seal():
    if digest() != read(OLD / "second_lock.json"):
        raise ValueError("prior freeze")
    keys = "generations lab review validated inferred monitor surgery history".split()
    paths = (
        list(HERE.glob("*.py"))
        + [HERE / (k + ".json") for k in keys]
        + [OLD / "confirmation.json"]
    )
    return {
        p.relative_to(HERE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(paths)
    }


def numeric(key, raw):
    txt = raw.decode("utf-8-sig")
    delim = max([",", ";", "\t"], key=txt.splitlines()[0].count)
    rows = [row for row in csv.reader(io.StringIO(txt), delimiter=delim) if row]
    head, rows = rows[0], rows[1:]
    if key in R and len(rows) != R[key][1]:
        raise ValueError("R rows")
    if len(rows) < 26:
        raise ValueError("small source")
    cols = []
    names = []
    for i, name in enumerate(head):
        if (i == 0 and key in R) or name.lower().strip() in (
            "",
            "id",
            "obs",
            "index",
            "case",
            "rownames",
            "year_id",
        ):
            continue
        try:
            vals = np.array([float(r[i]) for r in rows])
        except (ValueError, IndexError):
            continue
        if not np.isfinite(vals).all() or np.ptp(vals) == 0:
            continue
        if np.array_equal(vals, np.arange(len(rows)) + vals[0]):
            continue
        names.append(name)
        cols.append(vals)
    if len(cols) < 2:
        raise ValueError("not enough complete columns " + key)
    target = R[key][2] if key in R else 0
    y = cols.pop(target)
    return (np.stack(cols, axis=1), y), names.pop(target)


def acquire(key, cache, pin):
    if key in P:
        with patch.dict(previous.tables.P, P):
            data, h = previous.acquire(key, cache, pin)
        return data, h, "target"
    path = cache / (key + ".csv")
    if key in R:
        url = (
            "https://raw.githubusercontent.com/vincentarelbundock/Rdatasets/"
            + previous.tables.REV
            + "/csv/"
            + R[key][0]
            + "/"
            + path.name
        )
    else:
        url = (
            "https://raw.githubusercontent.com/statsmodels/statsmodels/"
            + STATS
            + "/statsmodels/datasets/"
            + key
            + "/"
            + S[key]
            + ".csv"
        )
    if not path.exists():
        for i in range(4):
            try:
                with urlopen(url, timeout=45) as h:
                    raw = h.read(16000001)
                break
            except (TimeoutError, URLError):
                if i == 3:
                    raise
                time.sleep(i + 2)
        if len(raw) > 16000000 or pin and sha256(raw).hexdigest() != pin:
            raise ValueError("source drift")
        with path.open("xb") as f:
            f.write(raw)
    raw = path.read_bytes()
    h = sha256(raw).hexdigest()
    if pin and pin != h:
        raise ValueError("hash drift")
    data, target = numeric(key, raw)
    return data, h, target


def alternative(route, src, prior, k, first):
    # The reference remains the OLD masked policy for a second, harder comparison.
    a = list(states(route, src, k))
    b = list(states(route, prior, k))
    cross = [b[i][-1].loss - a[i][-3].loss for i in range(len(a))]
    return dict(
        gain=sum(cross),
        later=sum(abs(x) for x in cross[first:]) if first else None,
        moves=sum(x[0] != y[0] for x, y in zip(a, b)),
        masked_moves=sum(x[1] != y[1] for x, y in zip(a, b)),
    )


def grade(group, off, cap, bundle_):
    relation, pools, test = bundle_
    base = programs()[0][1]
    candidate = read(HERE / "surgery.json")["source"]
    new = read(HERE / "review.json")[read(HERE / "validated.json")["challenger"]][
        "text"
    ]
    results = {}
    for job in (14, 23):
        tables = e.bank(group, job, off, cap)
        pool = pools[str((job, off, cap))]
        res = {}
        for name, s in [("original", base), ("direct", new), ("splice", candidate)]:
            events = []
            for r in e.routes(tables):
                item = audit(r, s, 0, relation, pool, test)
                if off and item["tools"] or not cap and item["calls"] != 2304:
                    raise ValueError("budget or isolation")
                if cap and item["cycles"] > sum(
                    384 * z["telemetry"]["actions"]["field4"][2] for z in group.values()
                ):
                    raise ValueError("work ceiling")
                item["old_mask"] = alternative(r, s, base, 0, item["joint"])
                events.append(item)
            res[name] = dict(rows=events, report=totals(events))
        res["B"] = previous.fixed(group, job, off, cap)
        results[str(job)] = res
    return results


def stress(route, s, k, receipt):
    # Additional blocks at the last domain clock. The policy is not given the endpoint.
    extra = [(route[-1][0], row) for _, row in reversed(route)]
    continued = states(route + extra, s, k)
    tests = 0
    for r in continued:
        residual = delta(r[-3], r[-2], r[-1])
        for j, t in enumerate(receipt["partial"]):
            if t and r[5] > t:
                tests += 1
                if residual[j]:
                    raise ValueError("extension refuted")
    return tests


def cohort(group, local, bundle_):
    relation, pools, test = bundle_
    designs = programs()[1]
    rows = []
    extra = 0
    for job, off, g in [(14, False, group), (23, True, local)]:
        for route in e.routes(e.bank(g, job, off)):
            records = groups_for(
                route, designs, relation, pools[str((job, off, False))], test
            )
            for (s, k, _), receipt in zip(designs, records):
                extra += stress(route, s, k, receipt)
            rows.extend(records)
    return dict(
        summary=totals(rows),
        comparisons=extra,
        dates=[[r["legacy"], r["joint"], *r["partial"]] for r in rows],
        witnesses=[r["first_witness"] for r in rows],
    )


def execute(tag, cache):
    if seal() != read(HERE / "lock.json"):
        raise ValueError("protocol drift")
    path = HERE / (tag + ".json")
    known = read(path) if path.exists() else {}
    cache.mkdir(exist_ok=True, parents=True)
    names, seed = {"r": (R, 21161748), "s": (S, 21277152), "p": (P, 21301686)}[tag]
    groups = [{}, {}]
    sources = {}
    timing = {}
    for i, key in enumerate(names):
        data, pin, target = acquire(
            key, cache, known.get("sources", {}).get(key, {}).get("sha")
        )
        local = previous.without_tools(data, seed + 100 * i)
        full, clock = previous.replay(data, seed + 100 * i)
        if local != [[a, b, {k: w[k] for k in e.LOCAL}] for a, b, w in full]:
            raise ValueError("local drift")
        sources[key] = dict(
            sha=pin,
            shape=list(data[0].shape),
            target=target,
            trace=e.hash_of(full),
            isolated=e.hash_of(local),
        )
        if known and known["sources"][key] != sources[key]:
            raise ValueError("trace drift")
        timing[key] = known.get("telemetry", {}).get(key, clock)
        for g, rows in zip(groups, [full, local]):
            g[key] = dict(rows=rows, telemetry=timing[key])
        (cache / (key + ".json")).write_text(
            json.dumps(dict(rows=full, telemetry=clock))
        )
        print(key, target, data[0].shape, clock["cpu_ns"] // 1000000, flush=True)
    bundle_ = bundle()
    tests = {}
    for cap in (False, True):
        scores = {
            mode: grade(groups[m], bool(m), cap, bundle_)
            for m, mode in enumerate(["on", "off"])
        }
        scores["fixed"] = {
            k: previous.fixed(groups[0], k, False, cap)
            for k in ("field4", "knn", "both", "random", "own")
        }
        tests["work" if cap else "calls"] = scores
    result = cohort(*groups, bundle_)
    print(result["summary"], result["comparisons"], flush=True)
    put(path, dict(sources=sources, telemetry=timing, tests=tests, cohort=result))


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "lock.json", seal())
    else:
        execute(sys.argv[1], Path(sys.argv[2]))
