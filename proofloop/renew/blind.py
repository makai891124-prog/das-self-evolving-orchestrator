"""Prospective tests. No optimizer access to the new measurements."""

from .audit import *
from ..reach import blind
from ..reach_context import seal as earlier
from hashlib import sha256
from unittest.mock import patch
import json, sys

PANELS = {
    "economy": (
        "AER",
        22168091,
        {
            "Electricity1955": 159,
            "FrozenJuice": 612,
            "Journals": 180,
            "RecreationDemand": 659,
            "USAirlines": 90,
            "SportsCards": 148,
        },
    ),
    "society": (
        "carData",
        22201244,
        {
            "Baumann": 66,
            "Ericksen": 66,
            "Freedman": 110,
            "Ginzberg": 82,
            "Depredations": 434,
            "Salaries": 397,
        },
    ),
    "field": (
        "Stat2Data",
        22391271,
        {
            "HighPeaks": 46,
            "LeafWidth": 252,
            "Perch": 56,
            "MetabolicRate": 305,
            "PeaceBridge2003": 156,
            "TechStocks": 504,
        },
    ),
}


def freeze():
    if earlier() != read(OLD / "context_lock.json"):
        raise ValueError("ancestor changed")
    paths = (
        list(HERE.glob("*.py"))
        + [
            HERE / (k + ".json")
            for k in ("generation", "history", "model", "schedule", "audit")
        ]
        + [
            OLD / "confirmation.json",
            OLD / "context_lock.json",
            OLD.parent / "reach_context.py",
        ]
    )
    return {
        p.relative_to(HERE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(paths)
    }


def acquire(tag, cache, known):
    package, seed, names = PANELS[tag]
    sources = {}
    timing = {}
    groups = [{}, {}]
    cache.mkdir(exist_ok=True, parents=True)
    with patch.dict(blind.R, {k: (package, n, -1) for k, n in names.items()}):
        for i, k in enumerate(names):
            data, pin, target = blind.acquire(
                k, cache, known.get("sources", {}).get(k, {}).get("sha")
            )
            clean = blind.previous.without_tools(data, seed + 100 * i)
            full, clock = blind.previous.replay(data, seed + 100 * i)
            if clean != [[a, b, {t: w[t] for t in e.LOCAL}] for a, b, w in full]:
                raise ValueError("local trace")
            if any(set(w) != set(e.LOCAL) for a, b, w in clean):
                raise ValueError("unisolated")
            sources[k] = dict(
                sha=pin,
                target=target,
                trace=e.hash_of(full),
                isolated=e.hash_of(clean),
                shape=list(data[0].shape),
            )
            if known and sources[k] != known["sources"][k]:
                raise ValueError("changed trace")
            timing[k] = known.get("telemetry", {}).get(k, clock)
            for group, rows in zip(groups, (full, clean)):
                group[k] = dict(rows=rows, telemetry=timing[k])
            (cache / (k + ".json")).write_text(
                json.dumps(dict(rows=full, telemetry=clock))
            )
            print(k, target, data[0].shape, clock["cpu_ns"] // 1000000, flush=True)
    return groups, timing, sources


def version_probe(cases, book):
    # New combination: replace only the actor, retaining the original shadow.
    # Clock rollback to a nonzero intermediate value is not a development reset.
    stats = Counter()
    tree = read(HERE / "schedule.json")["tree"]
    table = index(book)
    for n, (s, r, k), p, tail in cases:
        for mode in ("actor", "partial"):
            key = (MUTANT, r, k) if mode == "actor" else (s, r, k)
            q = (
                p
                if mode == "actor"
                else tuple(v // 2 if i < 6 else v for i, v in enumerate(p))
            )
            old = Ticket((n,), r, k)
            now = old.check((n,), key, q, book, compiled=table, tree=tree)
            certified = exact(key, q)
            stats[mode + "_n"] += 1
            stats[mode + "_" + now] += 1
            stats[mode + "_miss"] += certified and now == "deferred"
            first = first_change(key, q, tail)
            if first and (now in ("rechecked", "reuse") or certified):
                raise ValueError("policy change contradiction")
            stats[mode + "_reversal"] += bool(first)
    return stats


def run_panel(tag, cache):
    if freeze() != read(HERE / "lock.json"):
        raise ValueError("protocol changed")
    path = HERE / (tag + ".json")
    known = read(path) if path.exists() else {}
    groups, timing, sources = acquire(tag, cache, known)
    model = read(HERE / "model.json")
    book = loadbook(model["book"])
    tables = {}
    fixed = {}
    for cap in (False, True):
        cost = "work" if cap else "calls"
        fixed[cost] = {
            k: blind.previous.fixed(groups[0], k, False, cap)
            for k in ("random", "own", "both", "field4", "knn")
        }
        ceiling = sum(384 * v["actions"]["field4"][2] for v in timing.values())
        if any(
            z["cycles"] > ceiling if cap else z["calls"] != 2304
            for z in fixed[cost].values()
        ):
            raise ValueError("baseline")
        tables[cost] = {}
        for j, off in product((14, 23), (False, True)):
            pool = list(e.routes(e.bank(groups[int(off)], j, off, cap)))
            cross = [factorial(r, j, off, cap) for r in pool]
            if cap and any(x["cycles"] > ceiling for a in cross for x in a["cells"]):
                raise ValueError("ceiling")
            check_design(cross)
            cases = list(examples(pool))
            trials = studied(book, model["scheduler"], cases, model["tests"])
            stats = version_probe(cases, book)
            print(cost, j, off, contrast(cross), trials["suffix"], flush=True)
            tables[cost][str((j, off))] = dict(
                rows=cross, report=contrast(cross), validation=trials, shift=stats
            )
    put(path, dict(sources=sources, telemetry=timing, fixed=fixed, tables=tables))


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "lock.json", freeze())
    else:
        run_panel(sys.argv[1], Path(sys.argv[2]))
