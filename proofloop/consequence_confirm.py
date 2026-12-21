"""Prospective fourth batch. Revised programs cannot access new outcomes before sealing."""

from .consequence.unseen import *
from .consequence.report import (
    build,
    program_run,
    column_sum,
    restricted,
    summary,
    EARLY,
    LATE,
)
from .consequence_review import evolve
from copy import deepcopy

R4 = {"wtloss": ("MASS", 52, [1, 2]), "DNase": ("datasets", 176, [2, 3])}
P4 = {
    "594_fri_c2_100_5": 100,
    "665_sleuth_case2002": 147,
    "666_rmftsa_ladata": 508,
    "strogatz_glider1": 400,
}


def seal():
    if lock() != read(HERE / "lock.json"):
        raise ValueError("changed original lock")
    files = [
        HERE / (x + ".json") for x in ("r", "p", "s", "revision", "critics", "lock")
    ] + [HERE.parent / x for x in ("consequence_review.py", "consequence_confirm.py")]
    return {
        x.name: sha256(x.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for x in files
    }


def shift(data):
    # Every seed is used once. Future jobs are assigned from a different table.
    names = list(data)
    alt = {}
    for i, name in enumerate(names):
        first = data[name]["rows"]
        second = data[names[(i + 1) % len(names)]]["rows"]
        alt[name] = {"rows": [first[j] if j in EARLY else second[j] for j in range(64)]}
    return alt


def verdict(data, clean, measures):
    prior = read(HERE / "policy.json")
    stage = prior["stages"][-1]
    rev = read(HERE / "revision.json")
    result = {}
    for mode, off, bank in [("on", False, data), ("off", True, clean)]:
        fees = stage["fees"]
        base = stage[mode]["selection"]
        revised = rev["schedule"][mode]
        static = [[k, "hold", z] for k, _, z in base]
        for context, info in [("same", bank), ("next", shift(bank))]:
            blocks = build(info, off, fees, prior["controls"])
            for label, plan in [
                ("before", base),
                ("revised", revised),
                ("hold", static),
            ]:
                v = program_run(info, blocks, off, fees, plan, prior["repairs"])
                metrics = column_sum(v)
                if off and metrics[2] != 0:
                    raise ValueError("withdrawal")
                rec = dict(total=metrics, jobs=v)
                rec["domains"] = [
                    column_sum(
                        program_run(
                            {k: info[k]}, [b], off, fees, plan, prior["repairs"]
                        )
                    )
                    for k, b in zip(info, blocks)
                ]
                if context == "same":
                    rec["limited"] = restricted(
                        info,
                        measures,
                        off,
                        fees,
                        plan,
                        prior["repairs"],
                        stage[mode]["limit"] // stage["tables"],
                    )
                result[mode + "_" + context + "_" + label] = rec
    return result


def execute(cache):
    if seal() != read(HERE / "confirmation_lock.json") or evolve() != read(
        HERE / "revision.json"
    ):
        raise ValueError("revision drift")
    cache.mkdir(exist_ok=True, parents=True)
    path = HERE / "confirmation.json"
    stored = read(path) if path.exists() else {}
    sources = {}
    records = {}
    clean = {}
    with patch.dict(external.SMALL, R4), patch.dict(tables.P, P4):
        for j, name in enumerate([*R4, *P4]):
            fn = external.acquire if name in R4 else tables.load
            data, pin = fn(
                name, cache, stored.get("sources", {}).get(name, {}).get("sha")
            )
            seed = 19223301 + j * 100
            isolated = without_tools(data, seed)
            rows, t = replay(data, seed)
            if [[a, b, {k: d[k] for k in LOCAL}] for a, b, d in rows] != isolated:
                raise ValueError("leak")
            sources[name] = dict(
                sha=pin,
                trace=hash_of(rows),
                isolated=hash_of(isolated),
                shape=list(data[0].shape),
            )
            clean[name] = dict(rows=isolated)
            records[name] = dict(rows=rows, telemetry=t, hash=hash_of(rows))
            (cache / (name + ".json")).write_text(json.dumps(records[name]))
            print(name, t["cpu_ns"] // 1000000, flush=True)
    costs = stored.get("telemetry") or {k: v["telemetry"] for k, v in records.items()}
    result = verdict(records, clean, costs)
    put(
        path,
        dict(
            sources=sources,
            telemetry=costs,
            verdict=result,
            **summary(records, clean, costs)
        ),
    )
    for k, r in result.items():
        print(k, r["total"])


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "confirmation_lock.json", seal())
    else:
        execute(Path(sys.argv[1]))
