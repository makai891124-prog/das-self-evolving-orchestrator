"""After-test diagnostic. Rank upper bounds for nested physical choice sets."""

from .recall44 import archived as archived
from . import retest49 as rpt
from collections import Counter
import json

b, f = rpt.b, rpt.f


def compare(z):
    y = z["scores"]
    plan, trial, skip, ready = rpt.reconstruct(z, [0, 1, 2])
    # The new controller has exactly the first 53 points of the all-read path.
    assert plan[0] == 0 and trial["index"] == z["actual"][0]
    actual = y[trial["index"]]
    ideal = min(y[trial["zero"]], y[trial["one"]])
    # Exclude the reserve fallback that silently generates a new point.
    old = [y[4 + j] for j in range(4) if z["order"][j][1] != z["order"][0][1]]
    all_reserved = min(old) if ready else y[0]
    refreshed = min(y[:8]) if ready else y[0]
    assert actual >= ideal >= all_reserved >= refreshed >= min(y)
    assert refreshed <= y[0]
    assert not ready or min(ideal, y[skip]) == ideal
    # Best OR over just the original schedule and the actual all-read proposal.
    compatible = min(actual, y[0])
    blocked = ready and y[0] < all_reserved
    if blocked:
        assert z["moves"][0] not in [z["order"][k][1] for k in range(4)]
    endpoints = dict(
        taken=actual,
        perfect=ideal,
        prior=all_reserved,
        recompute=refreshed,
        add_read=compatible,
        tree=min(y),
    )
    return dict(
        id=z["id"],
        ready=ready,
        blocked=blocked,
        against_read={k: f.diff(v, y[0]) for k, v in endpoints.items()},
        against_old={k: f.diff(v, z["reference"][0]) for k, v in endpoints.items()},
        signal=trial["bit"],
        saved=f.diff(actual, y[trial["zero"]]),
        turned=f.diff(actual, y[trial["reverse"]]),
    )


def describe(rows):
    result = {}
    for measure in ("against_read", "against_old"):
        result[measure] = {
            k: f.count(z[measure][k] for z in rows) for k in rows[0][measure]
        }
    result.update(
        n=len(rows),
        blocked=sum(z["blocked"] for z in rows),
        examples=[z["id"] for z in rows if z["blocked"]][:3],
        relative_zero=f.count(z["saved"] for z in rows),
        reversed=f.count(z["turned"] for z in rows),
    )
    return result


def run():
    assert rpt.policies()["active"] == [0, 1, 2]
    groups = [[], [], []]
    for t in f.TAGS:
        for i in range(2):
            doc = b.read(rpt.h.HOME / f"{t}{i}.json")
            for key, records in doc.items():
                for record in records:
                    for a, k in enumerate(b.ARMS):
                        groups[a].append(compare(record[k]))
    result = {}
    for flip in (0, 1):
        for k, g in zip(b.ARMS, groups):
            rows = [z for z in g if int(z["id"][2][-1]) == flip]
            rest = [z for z in rows if z["id"][1] not in ("maxflow", "star")]
            result[str(flip) + k] = dict(
                full=describe(rows),
                removed=describe(rest),
                per_batch=[
                    describe([z for z in rows if z["id"][0] == i]) for i in (10, 11)
                ],
            )
    return result


if __name__ == "__main__":
    d = run()
    b.put(f.ROOT / "ceiling49.json", d)
    print("BOUND49", d["0main"]["full"])
