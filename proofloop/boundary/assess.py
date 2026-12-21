"""Equal paid labels, equal tool mix, and leave-one-domain-out sensitivity."""

from collections import Counter
from .ledger import OLD, read
from ..summit.program import run, parse

FIXED = ["own", "both", "knn", "random", "field0", "field4", "field10"]
SCHEDULE = ["s1", "s2", "s3", "s4", "w1", "w2", "w3", "w4", "off", "on", "uncorrected"]
TESTS = (
    [
        ("on", k)
        for k in (
            "off",
            "own",
            "both",
            "knn",
            "field0",
            "field4",
            "field10",
            "uncorrected",
            "on_swap",
        )
    ]
    + [
        ("off", k)
        for k in (
            "off_swap",
            "own",
            "both",
            "knn",
            "random",
            "field0",
            "field4",
            "field10",
        )
    ]
    + [("adaptive", k) for k in ("swap", "equal", "prior")]
    + [("s" + str(i + 1), "s" + str(i)) for i in range(1, 4)]
)


def gate(gains):
    f = parse(read(OLD / "gate.json")["text"], "judge")
    zeros = [0] * len(gains)
    return run(f, zeros, gains, zeros, zeros)


def outcomes(rows):
    n = len(rows) // 2
    result = []
    for i, r in enumerate(rows):
        dec = r["choices"]
        curves = r["curves"]
        totals = {k: curves[k][2] for k in FIXED}
        totals.update({k: curves[dec[k]][2] for k in SCHEDULE})
        for mode in ["on", "off"]:
            j = i // n * n + (i + 1) % n
            totals[mode + "_swap"] = curves[rows[j]["choices"][mode]][2]
        for k, b in [
            ("adaptive", dec["visits"]),
            ("swap", 30 - dec["visits"]),
            ("equal", 15),
            ("prior", dec["prior_visits"]),
        ]:
            totals[k] = curves["own"][(b - 12) // 3]
        result.append(totals)
    for i in range(0, len(rows), 2):
        if any(
            rows[i]["choices"][k] + rows[i + 1]["choices"][k] != 30
            for k in ["visits", "prior_visits"]
        ):
            raise ValueError("block cost")
    return result


def exact(rows, mode):
    # Expectation over uniform fixed-point-free permutations within the same direction.
    n = len(rows) // 2
    total = 0
    for group in (rows[:n], rows[n:]):
        counts = Counter(r["choices"][mode] for r in group)
        for r in group:
            actual = r["curves"][r["choices"][mode]][2]
            total += sum(v * (r["curves"][k][2] - actual) for k, v in counts.items())
    return total


def metrics(batches):
    scores = {k: outcomes(v) for k, v in batches.items()}
    order = list(scores)
    flat = [r for rows in scores.values() for r in rows]
    detail = {}
    for a, b in TESTS:
        sep = [sum(r[b] - r[a] for r in scores[k]) for k in order]
        delta = [r[b] - r[a] for r in flat]
        units = (
            [delta[i] + delta[i + 1] for i in range(0, len(delta), 2)]
            if a == "adaptive"
            else delta
        )
        detail[a + "-" + b] = dict(
            domains=sep,
            net=sum(delta),
            passed=gate(sep),
            wins=sum(t > 0 for t in units),
            ties=units.count(0),
            losses=sum(t < 0 for t in units),
        )
    frequency = {
        m: dict(Counter(r["choices"][m] for v in batches.values() for r in v))
        for m in SCHEDULE + ["visits"]
    }
    exacts = {}
    for m in ["on", "off"]:
        v = [exact(rows, m) for rows in batches.values()]
        exacts[m] = dict(
            numerators=v,
            denominator=len(next(iter(scores.values()))) // 2 - 1,
            passed=gate(v),
        )
    return dict(
        order=order,
        episodes=len(flat),
        losses={k: sum(r[k] for r in flat) for k in flat[0]},
        frequency=frequency,
        tests=detail,
        permutation=exacts,
    )
