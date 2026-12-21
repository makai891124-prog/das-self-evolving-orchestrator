"""External tables come from a pinned catalogue. Timings are archived observations."""

from .revise import *
from ..renew_paths import lock, acquire, blind, HERE as PREVIOUS
from ..renew.audit import factorial, contrast, check_design
from hashlib import sha256
from itertools import product

NEW = {
    "public": (
        "openintro",
        23123701,
        {
            "ssd_speed": 54,
            "starbucks": 77,
            "exam_grades": 233,
            "duke_forest": 98,
            "cpu": 875,
            "earthquakes": 123,
        },
    ),
    "lab": (
        "robustbase",
        23271380,
        {
            "milk": 86,
            "pulpfiber": 62,
            "wagnerGrowth": 63,
            "foodstamp": 150,
            "possumDiv": 151,
            "epilepsy": 59,
        },
    ),
    "crops": (
        "agridat",
        23311481,
        {
            "ansari.wheat.uniformity": 768,
            "bancroft.peanut.uniformity": 216,
            "baker.strawberry.uniformity": 700,
            "coombs.rice.uniformity": 54,
            "christidis.cotton.uniformity": 1024,
            "batchelor.walnut.uniformity": 280,
        },
    ),
}


def freeze():
    if lock() != read(PREVIOUS / "second.json"):
        raise ValueError("v22 drift")
    files = (
        list(HERE.glob("*.py"))
        + [
            HERE / (k + ".json")
            for k in ("generation", "learned", "portfolio", "refit", "prices")
        ]
        + [
            PREVIOUS / "second.json",
            PREVIOUS / "continuation.json",
            PREVIOUS.parent / "renew_paths.py",
        ]
    )
    return {
        p.relative_to(HERE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in files
    }


def raw_paths(groups):
    # Start all designs before the pilot, irrespective of old certificates.
    for cap, j, off in product((False, True), (14, 23), (False, True)):
        for route in e.routes(e.bank(groups[int(off)], j, off, cap)):
            for src, k, _ in DESIGNS:
                yield "raw", (src, src, k), (0,) * 9, route


def accounting(groups):
    report = {}
    for cap in (False, True):
        records = {}
        limit = sum(
            384 * v["telemetry"]["actions"]["field4"][2] for v in groups[0].values()
        )

        def validate(row, off):
            if (
                (off and row["tools"])
                or (cap and row["cycles"] > limit)
                or (not cap and row["calls"] != 2304)
            ):
                raise ValueError("resource")

        for j, off in product((14, 23), (False, True)):
            items = [
                factorial(r, j, off, cap)
                for r in e.routes(e.bank(groups[int(off)], j, off, cap))
            ]
            check_design(items)
            for z in items:
                for row in z["cells"]:
                    validate(row, off)
            records[str((j, off))] = dict(
                contrast=contrast(items),
                original=[z["cells"][0] for z in items],
                fixed=[z["cells"][2] for z in items],
            )
        fixed = {
            name: blind.previous.fixed(groups[0], name, False, cap)
            for name in ("knn", "field4", "both", "own", "random")
        }
        for v in fixed.values():
            validate(v, False)
        report["work" if cap else "calls"] = dict(records=records, fixed=fixed)
    return report


def assess(groups, known):
    plan = read(HERE / "prices.json")
    modes = plan["modes"]
    items = checked(groups)
    records = review(sample(items), modes)
    raw = review(sample(raw_paths(groups)), modes)
    if known:
        logs = known["timing"]
        # Recompute all ledger results, not other machines' clocks.
        reference = cost("walk", items)
        for m in modes:
            if cost(m, items) != reference:
                raise ValueError("ledger mismatch")
    else:
        logs = measure_live(items, modes, 5)
    performance = choose(logs, records)
    print(
        "independent",
        records["Y"],
        "all",
        raw["Y"],
        "plan",
        plan["plan"]["winners"],
        performance["winners"],
        flush=True,
    )
    return dict(
        perturbed=records,
        raw=raw,
        timing=logs,
        actual=performance,
        precommitted=plan["plan"]["winners"],
    )


def execute(tag, cache):
    if freeze() != read(HERE / "lock.json"):
        raise ValueError("freeze")
    initialize()
    revised()
    path = HERE / (tag + ".json")
    known = read(path) if path.exists() else {}
    with patch.dict(PANELS, NEW):
        groups, prices, sources = acquire(tag, cache, known)
    print("collected", tag, flush=True)
    report = accounting(groups)
    result = assess(groups, known)
    put(path, dict(sources=sources, telemetry=prices, jobs=report, **result))


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "lock.json", freeze())
    else:
        execute(sys.argv[1], Path(sys.argv[2]))
