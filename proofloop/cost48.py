"""Physical v47b-only counterfactuals, independent of the next router.

Run with python -B -m proofloop.cost48. W/L/T arrays compare the named left
policy to the right one. Add --cases to display the per-prefix paid receipts.
"""

from collections import Counter
from copy import copy
from hashlib import sha256
import json
import sys

from . import reserve47, retest47 as archive
from .meter47 import Meter, compare, rank_trace, decide
from .query47 import world as w


ROUTES = ("FF", "LF", "FL", "F0", "L0")


def detached(tape):
    actor = copy(tape)
    actor.row = actor.obj = None
    actor.memo = {}
    return actor


def proposals(actor, path, params):
    n, law, fixed, ranks = params
    pair = tuple(decide(actor, path, *params, mode) for mode in (False, True))
    reference = w.read_modes(actor, path, n, law, fixed, ranks)[0]
    assert pair == tuple(reference[:2])
    return pair


def precommit(actor, common, params, first):
    # Fix the final action before seeing the value of the first one. Preserve
    # its occupied coordinate and the true clock, but freeze scoring at 52.
    n, law, fixed, ranks = params
    t = 53 - len(actor.start)
    seen = {x for _, x in common} | {first}
    opts = [None if x in seen else x for x in actor.menu(common, t)]
    arena = w.v.Arena(actor)
    arena.fixed = fixed
    point = opts[arena.action(law, list(common), t, opts)]
    if point is None:
        # The random replacement checks coordinates only. No future value.
        point = actor.replace(common + ((common[0][0], first),), t)
    assert point not in seen
    return point


def replay(tape, common, params, route):
    meter = Meter(tape.obj)
    actor = detached(tape)
    path = tuple(meter.pay(x) for _, x in common)
    meter.check(52)
    assert path == common
    f, l = proposals(actor, path, params)
    assert f != l
    first = f if route[0] == "F" else l
    second = l if route == "FL" else None
    if route.endswith("0"):
        second = precommit(actor, path, params, first)
    path += (meter.pay(first),)
    meter.check(53)
    if second is None:
        second = proposals(actor, path, params)[0]
    path += (meter.pay(second),)
    meter.check(54)
    assert min(meter.points.values()) == min(y for y, _ in path)
    return path[-2:]


def inspect(tape, record):
    pay, n, law, fixed, r, _, x = w.start(tape, 0)
    assert len(pay) == 49 and tuple(r) == rank_trace(pay, n)
    assert record["eligible"] == bool(x) and record["prefix"] == len(tape.start)
    params = n, law, fixed, r
    actor = detached(tape)
    common = pay
    for _ in range(3):
        point = decide(actor, common, *params, False)
        common += (w.buy(tape, point),)
    w.v.query_meter(tape.row, 52 - len(tape.start))
    assert len({x for _, x in common}) == 52
    f, l = proposals(actor, common, params)
    assert (f != l) == ("2" in record["sig"])
    if f == l:
        return None
    assert record["sig"]["2"][:93] == x
    receipts = {k: replay(tape, common, params, k) for k in ROUTES}
    assert receipts["FF"][0] == receipts["F0"][0] == receipts["FL"][0]
    assert receipts["LF"][0] == receipts["L0"][0] == receipts["FL"][1]
    best = min(y for y, _ in common)
    scores = {k: [y for y, _ in tail] for k, tail in receipts.items()}
    end = {k: min(best, *v) for k, v in scores.items()}
    lf = compare(end["LF"], end["FF"])
    assert lf == archive.duel(int(record["win"], 16), 2, 0)
    assert lf == -record["guard"]["late"]
    built = record["id"]["built"]
    if built != 1:
        assert record["delta"]["old"] == (lf if built == 2 else 0)
    # FL is a union of the two first moves, so it cannot beat BOTH full paths.
    assert end["FL"] == min(best, scores["FF"][0], scores["LF"][0])
    assert min(end["FF"], end["LF"]) <= end["FL"]
    return dict(
        built=built,
        best52=best,
        scores=scores,
        end=end,
        changed=[receipts[k + "F"][1][1] != receipts[k + "0"][1][1] for k in "FL"],
        shared54=receipts["FF"][1][1] == receipts["LF"][1][1],
        same_sets=[receipts["FF"][1][1] == l, receipts["LF"][1][1] == f],
    )


def cases():
    stamps = {
        (t, k): h
        for group in archive.load(archive.Q / "remote.json").values()
        for t, k, h in group
    }
    policy = w.v.policies()[0]
    rows = []
    cost = Counter()
    for tag in reserve47.SIZES:
        for b in (0, 1):
            table = archive.load(archive.Q / f"{tag}{b}.json")
            for off in (0, 1):
                key = f"{b}_{off}_0"
                assert archive.fingerprint(table[key]) == stamps[tag, key]
                for i, task, seed in reserve47.fresh(tag, b, bool(off), False):
                    prior_row = task(0, 0)
                    prior = w.v.play(policy, prior_row, None, 0, False)[0]
                    w.v.query_meter(prior_row, 18)
                    cost["prior"] += 18
                    for j in range(4):
                        row = table[key][4 * i + j]
                        assert (row["i"], row["j"]) == (i, j)
                        trip = [task(1 + j, 11 + 5 * u + j) for u in range(2)]
                        start = w.v.base(policy, prior, trip, w.v.fixed())[1]
                        w.v.query_meter(trip[0], len(start))
                        tape = w.v.Tape(trip[0], start, seed + 800 + j)
                        result = inspect(tape, row["main"])
                        cost["screen"] += 52
                        if result is not None:
                            rows.append(dict(idx=[tag, key, i, j], **result))
                            cost["branches"] += 3 * 54
                            cost["precommit"] += 2 * 54
    assert cost["screen"] == 576 * 52 and len(rows) == 60
    return rows, dict(cost, total=sum(cost.values()))


def summarize(rows):
    def tally(seq):
        c = Counter(seq)
        return [c[k] for k in (1, -1, 0)]

    def duel(a, b):
        return tally(compare(r["end"][a], r["end"][b]) for r in rows)

    def at53(r, k):
        return min(r["best52"], r["scores"][k][0])

    def outcomes(r):
        return compare(at53(r, "LF"), at53(r, "FF")), compare(
            r["end"]["LF"], r["end"]["FF"]
        )

    def wins(k):
        return dict(
            at53=sum(compare(at53(r, k), r["best52"]) > 0 for r in rows),
            at54=sum(compare(r["end"][k], at53(r, k)) > 0 for r in rows),
            by54=sum(compare(r["end"][k], r["best52"]) > 0 for r in rows),
            co_best=sum(
                compare(r["end"][k], min(r["end"]["FF"], r["end"]["LF"])) == 0
                for r in rows
            ),
        )

    def adapt(first, i):
        full, frozen = first + "F", first + "0"

        def better(r, k):
            return compare(r["end"][k], r["end"]["FL"])

        return dict(
            changed54=sum(r["changed"][i] for r in rows),
            vs_precommit=duel(full, frozen),
            vs_pair=duel(full, "FL"),
            pair_same_points=sum(r["same_sets"][i] for r in rows),
            # Post-hoc ceilings. They are not available to the decision maker.
            misses_if_oracle_last=sum(
                compare(
                    min(r["end"][full], r["end"]["FL"]),
                    min(r["end"]["FF"], r["end"]["LF"]),
                )
                < 0
                for r in rows
            ),
            follow_vs_pair_by_53={
                str(v): tally(
                    better(r, full)
                    for r in rows
                    if compare(r["scores"][full][0], r["best52"]) == v
                )
                for v in (-1, 0, 1)
            },
        )

    transitions = Counter(outcomes(r) for r in rows)
    return dict(
        n=len(rows),
        distinct_targets=len(
            {(t, k[0], i, j) for t, k, i, j in (r["idx"] for r in rows)}
        ),
        improvements={k: wins(k) for k in ROUTES[:3]},
        LF_vs_FF_53=tally(outcomes(r)[0] for r in rows),
        LF_vs_FF_54=duel("LF", "FF"),
        LF_vs_FF_transition={f"{a},{b}": v for (a, b), v in transitions.items()},
        adaptive={first: adapt(first, i) for i, first in enumerate("FL")},
        same_last_point=sum(r["shared54"] for r in rows),
        built_vs_FF=tally(
            compare(r["end"]["LF" if r["built"] == 2 else "FF"], r["end"]["FF"])
            for r in rows
            if r["built"] != 1
        ),
        # Ties at step 53 resolve to F in this retrospective diagnostic.
        greedy_miss=[
            r["idx"]
            for r in rows
            if (outcomes(r)[0] > 0) != (outcomes(r)[1] > 0) and outcomes(r)[1] != 0
        ],
        leaked_third_would_help=sum(
            compare(min(r["end"]["LF"], r["end"]["FF"]), r["end"]["FL"]) > 0
            for r in rows
        ),
    )


def run(detail=False):
    if not __debug__:
        raise SystemExit("Assertions required")
    rows, cost = cases()
    actual = [r for r in rows if r["built"] != 1]
    assert len(actual) == 50
    out = dict(
        costs=cost,
        WLT="positive=lower loss for left; steps 53/54 include earlier incumbent",
        reached=summarize(actual),
        all_forks=summarize(rows),
        batches=[summarize([r for r in actual if r["idx"][1][0] == b]) for b in "01"],
        digest=sha256(
            json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest(),
    )
    if detail:
        out["cases"] = rows
    return out


if __name__ == "__main__":
    print(json.dumps(run("--cases" in sys.argv[1:]), sort_keys=True))
