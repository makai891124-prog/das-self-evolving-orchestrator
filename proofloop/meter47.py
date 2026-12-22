"""Black-box physical check of query47.world.audit, exclusively on archived v46 targets.

Run with python -B -m proofloop.meter47. No scores from the virtual audit are used to
construct the physical receipts. Each path repurchases all 49 prefix points.
"""

from collections import Counter
from copy import copy
from hashlib import sha256
from unittest.mock import patch
import json
import math

from .query47 import world as w


def compare(a, b):
    return int(a < b - 1e-9) - int(b < a - 1e-9)


def rank_trace(path, n):
    losses = [min(y for y, _ in path[:n])] + [y for y, _ in path[n:]]
    order = [sum(v < target - 1e-9 for v in losses) for target in losses]
    return tuple(value - order[0] for value in order[1:])


def observation(path, n):
    assert len(path) == 50
    y, q = path[-1]
    prev = path[:-1]
    *r, u = rank_trace(path, n)
    differences = [compare(y, v) for v, _ in prev]
    closest = sorted(
        (sum((u - v) ** 2 for u, v in zip(x, q, strict=True)), i)
        for i, (_, x) in enumerate(prev)
    )
    return [
        u,
        u - min(r),
        u - r[-1],
        sum(v < u for v in r),
        differences.count(-1),
        differences.count(0),
        differences[closest[0][1]],
        sum(differences[i] for _, i in closest[:5]),
        sum(differences[n:]),
        sum(differences[-2:]),
        sum(bool(v) for v in differences[n:]),
        differences[-1],
    ]


class Meter:
    def __init__(self, obj):
        self.obj = obj
        obj.reset()
        self.points = {}
        self.check(0)

    def check(self, n):
        native = (
            self.obj.problem.state.evaluations
            if hasattr(self.obj, "problem")
            else self.obj.n
        )
        assert native == n == len(self.points)

    def pay(self, x):
        if x in self.points or len(self.points) == 54:
            raise ValueError("duplicate or excess purchase")
        y, point = self.obj.buy(list(x))
        assert tuple(point) == x and math.isfinite(y)
        self.points[x] = float(y)
        self.check(len(self.points))
        return float(y), x


def decide(tape, path, n, law, fixed, r, hide):
    # Only the scoring history changes. Reuse the frozen action model and generator.
    clock = len(path) - len(tape.start)
    points = tape.menu(path, clock)
    used = {x for y, x in path}
    actions = [None if x in used else x for x in points]
    scored = [
        pair
        for j, pair in enumerate(path)
        if not hide or j < n or j >= 49 or r[j - n] >= 0
    ]
    arena = w.v.Arena(tape)
    arena.fixed = fixed
    x = actions[arena.action(law, scored, clock, actions)]
    return tape.replace(path, clock) if x is None else x


def physical(tape, state, q, arm, forced=None):
    original, n, law, fixed = state[:4]
    # Remove both handles to the objective before asking the policy for any action.
    agent = copy(tape)
    agent.row = agent.obj = None
    agent.memo = {}
    meter = Meter(tape.obj)
    path = tuple(meter.pay(x) for y, x in original)
    assert path == original and len(path) == 49
    r = rank_trace(path, n)
    assert min(r) < 0
    query = None
    info = []
    first = decide(agent, path, n, law, fixed, r, False)
    if q:
        if forced is not None:
            z = forced
        elif q < 3:
            z = decide(agent, path, n, law, fixed, r, q == 2)
        else:
            z = agent.menu(path, 49 - len(agent.start), check=True)[q - 3]
            if z in meter.points:
                z = first
        query = meter.pay(z)
        meter.check(50)
        info = observation(path + (query,), n)

    hit = 0
    dropped = None
    logical = []
    for t in range(5):
        # A probe first enters the branch history at the instant that branch requests it.
        hide = (arm, t) in ((1, 0), (2, 3))
        x = decide(agent, path, n, law, fixed, r, hide)
        assert x not in {point for _, point in path}
        logical.append(x)
        if query and x == query[1]:
            assert not hit
            hit = t + 1
            receipt = query
        elif len(meter.points) == 54:
            # Request is known. Its score may not be read, even if a different run bought it.
            assert query and not hit and t == 4 and x not in meter.points
            dropped = x
            break
        else:
            receipt = meter.pay(x)
        path += (receipt,)
    meter.check(54)
    assert (len(path) == 53) == (dropped is not None)
    assert len(logical) == 5
    tail = tuple(meter.points)[49:]
    if query:
        assert tail[0] == query[1]
        assert int(hit > 0) + int(dropped is not None) == 1
    assert all(x in meter.points for x in logical if x != dropped)
    return info, logical, tail, min(meter.points.values()), hit


def reject(corruption):
    try:
        corruption()
    except (AssertionError, ValueError):
        return
    raise AssertionError("negative control was not rejected")


def replay(tape, state):
    paths = {}
    seen = set()
    info = []
    counts = Counter()
    end = []
    hits = []
    for q in range(10):
        for arm in range(3):
            obs, logical, tail, score, at = physical(tape, state, q, arm)
            if arm == 0:
                info.append(obs)
            assert info[q] == obs
            if not q:
                paths[arm] = logical
            assert paths[arm] == logical
            seen.update(tail)
            hits.append(int(bool(at)))
            end.append(score)
            counts["paths"] += 1
            counts["paid"] += 54
            if q:
                counts["prepaid"] += 1
                if at:
                    counts["hits"] += 1
                    counts["later_hit"] += int(at > 1)
                    counts["fifth_hit"] += int(at == 5)
                else:
                    counts["omitted"] += 1
                    counts["free_tail_would_improve"] += int(
                        compare(end[arm], score) > 0
                    )
    # The batch auditor should use one native evaluation per unique tail point.
    physical_buy = tape.obj.buy
    recorded = []

    def trace(z):
        recorded.append(tuple(z))
        return physical_buy(z)

    with patch.object(tape.obj, "buy", trace):
        row, ends = w.audit(tape, state)
    assert set(recorded) == seen and len(recorded) == len(seen)
    expected = dict(
        calls=len(seen),
        hits=hits,
        obs=info,
        r=list(rank_trace(state[0], state[1])),
        ranks=[sum(compare(x, y) > 0 for x in end) for y in end],
        y=[compare(y, end[0]) for y in end],
        el=compare(end[1], end[2]),
        ends=end,
    )
    actual = {**row, "ends": ends}

    def verify(d):
        for k, x in expected.items():
            assert d[k] == x, k

    verify(actual)
    if counts["free_tail_would_improve"]:
        leaked = [min(y, end[i % 3]) for i, y in enumerate(end)]
        reject(lambda: verify({**actual, "ends": leaked}))
        counts["rejected"] += 1
    # Deliberately overbill, flip reuse, swap a paid rank and falsify a final score.
    for field, bad in [
        ("calls", len(seen) + 1),
        ("hits", [1 - hits[3] if j == 3 else h for j, h in enumerate(hits)]),
        ("obs", [info[0], [info[1][0] + 1] + info[1][1:]] + info[2:]),
        ("ends", [end[0] + 1] + end[1:]),
    ]:
        reject(lambda: verify({**actual, field: bad}))
        counts["rejected"] += 1
    # Reject a repeated purchase and a 55th distinct one before invoking the objective.
    guard = Meter(tape.obj)
    for _, x in state[0]:
        guard.pay(x)
    reject(lambda: guard.pay(state[0][0][1]))
    for x in paths[0]:
        guard.pay(x)
    spare = tape.replace(tuple((y, x) for x, y in guard.points.items()), 0)
    assert spare not in guard.points
    reject(lambda: guard.pay(spare))
    guard.check(54)
    counts.update(guard_paid=54, rejected=2, states=1, unique_tail=len(seen))
    # Separate positive control. Inject a known last point into the probe list only.
    # This does not count as an observed late hit or change the frozen branch policy.
    last = paths[0][-1]
    forced = physical(tape, state, 9, 0, last)
    generate = w.candidates
    with patch.object(w, "candidates", lambda *args: generate(*args)[:-1] + [last]):
        synthetic, finals = w.audit(tape, state)
    assert forced[-1] == 5 and synthetic["hits"][27] == 1
    assert synthetic["obs"][9] == forced[0] and finals[27] == forced[3] == end[0]
    counts.update(forced_fifth=1, guard_paid=54, forced_audit_calls=synthetic["calls"])
    stable = {k: v for k, v in expected.items() if k != "ends"}
    return counts, stable


def select(panel, source, tag, batch, arm):
    # Choose the first eligible archived prefix, never by the result of a continuation.
    rows = w.read(source / f"{tag}{batch}.json")
    for key in sorted(rows, reverse=bool(batch)):
        for idx, item in enumerate(rows[key]):
            if not item[arm]["root"]:
                continue
            i, j = divmod(idx, 4)
            off, flip = map(int, key.split("_")[1:])
            f = w.v.policies()[0]
            _, task, seed = next(
                z for z in panel.fresh(tag, batch, bool(off), bool(flip)) if z[0] == i
            )
            prior = w.v.play(f, task(0, 0), None, 0, False)[0]
            trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
            model = w.v.fixed() if arm == "main" else w.v.BASELINE
            start = w.v.base(f, prior, trip, model)[1]
            tape = w.v.Tape(trip[0], start, seed + 800 + j)
            state = w.start(tape, int(arm == "bare"))
            assert state[-1] == item[arm]["root"]
            return [tag, key, i, j, arm], tape, state


def run():
    total = Counter()
    fingerprints = []
    for tag in w.A.TAGS:
        hits = 0
        for spec in [(w.panels46, w.A.Q, 0, "main"), (w.reserve46, w.B.Q, 1, "bare")]:
            panel, source, batch, arm = spec
            sample = select(panel, source, tag, batch, arm)
            if not sample:
                continue
            identifier, tape, state = sample
            counts, record = replay(tape, state)
            total.update(counts)
            fingerprints.append([identifier, record])
            hits += 1
        assert 1 <= hits <= 2, tag
    assert total["paths"] == 30 * total["states"]
    assert total["hits"] + total["omitted"] == total["prepaid"] == 27 * total["states"]
    assert total["hits"] and total["omitted"] and total["free_tail_would_improve"]
    stamp = sha256(
        json.dumps(fingerprints, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return dict(domains=len(w.A.TAGS), **total, digest=stamp)


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))
