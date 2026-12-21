"""Prospective replay. No code or outcome recovery from the new sources during training."""

from .learn import *
from ..refine.blind import (
    freeze as parent_lock,
    HERE as PREVIOUS,
    accounting,
    acquire,
    patch,
    PANELS,
)
from time import perf_counter_ns
from statistics import median

TESTS = {
    "markets": (
        "wooldridge",
        24205171,
        dict(admnrev=153, apple=660, attend=680, barium=131, campus=97, cement=312),
    ),
    "people": (
        "openintro",
        24212131,
        dict(
            bdims=507, daycare_fines=200, email50=50, evals=463, fastfood=515, gpa_iq=78
        ),
    ),
    "nature": (
        "Stat2Data",
        24232101,
        dict(
            BirdNest=84,
            BlueJays=123,
            Caterpillars=267,
            CloudSeeding2=108,
            CO2Hawaii=360,
            RailsTrails=104,
        ),
    ),
}


def freeze():
    if parent_lock() != read(PREVIOUS / "lock.json"):
        raise ValueError("v23 drift")
    files = (
        sorted(ROOT.glob("*.py"))
        + [ROOT / (n + ".json") for n in ("generation", "experiments", "order")]
        + [
            PREVIOUS / "lock.json",
            ROOT.parent / "refine_compare.py",
            ROOT.parent / "refine_cost.py",
        ]
    )
    return {
        p.relative_to(ROOT.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in files
    }


def one(policy, vs, name):
    if name == "immediate":
        return {v: int(any(emission(v, h)[0] for h in range(2))) for v in vs}
    if name in policy["trees"]:
        return {v: risk(policy["trees"][name], v) for v in vs}
    return rank({**policy, "trees": {}}, vs)[name] if name == "nearest" else uniform(vs)


def uniform(vs):
    vs = sorted(vs)
    Random(249811).shuffle(vs)
    return {v: i + 1 for i, v in enumerate(vs)}


def paid(v, route):
    src = SOURCES[v[8]]
    key = src, src, v[9]
    p = v[:8] + (0,)
    first = 0
    for t, event in enumerate(route, 1):
        p, d, _ = step(key, p, event)
        if not first and any(d):
            first = -t
    if len(route) != 48:
        raise ValueError("incomplete probe")
    return first


def protocol(policy):
    vs = list(map(tuple, policy["withheld"][0]))
    old = set(history()[1])
    if len(set(vs)) != 384 or old.intersection(vs) or not all(map(unknown, vs)):
        raise ValueError("test contamination")
    scores = {}
    timing = {}
    for name in ["random", "nearest", "immediate", *policy["trees"]]:
        scores[name] = one(policy, vs, name)
        times = []
        for _ in range(5):
            emission.cache_clear()
            e.decide.cache_clear()
            start = perf_counter_ns()
            other = one(policy, vs, name)
            times.append(perf_counter_ns() - start)
            if other != scores[name]:
                raise ValueError("nonrepeatable")
        timing[name] = median(times)
    return vs, scores, timing


def evaluation(vs, scores, groups):
    bank = routes(groups)
    results = {}
    for cap in [False, True]:
        all_obs = {
            v: tuple(paid(v, r) for r in bank[cap, (14, 23)[v[10]], bool(v[11])])
            for v in vs
        }
        for group in ["all", "on", "off"]:
            obs = {
                v: r
                for v, r in all_obs.items()
                if group == "all" or v[11] == int(group == "off")
            }
            report = measure(obs, scores)
            if len({z["probes"] for z in report.values()}) != 1:
                raise ValueError("budget")
            results[("work" if cap else "calls") + "_" + group] = report
    return results


def execute(tag, cache):
    if read(ROOT / "lock.json") != freeze():
        raise ValueError("drift")
    p = ROOT / (tag + ".json")
    previous = read(p) if p.exists() else {}
    policy = read(ROOT / "order.json")
    vs, scores, timing = protocol(policy)
    with patch.dict(PANELS, TESTS):
        groups, clocks, sources = acquire(tag, cache, previous)
    job = accounting(groups)
    results = evaluation(vs, scores, groups)
    for k, v in results.items():
        print(tag, k, {m: r["hits"] for m, r in v.items()}, flush=True)
    put(
        p,
        dict(
            sources=sources,
            telemetry=clocks,
            jobs=job,
            ordering=results,
            rank_ns=previous.get("rank_ns", timing),
            preselected=policy["chosen"],
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT / "lock.json", freeze())
    else:
        execute(sys.argv[1], Path(sys.argv[2]))
