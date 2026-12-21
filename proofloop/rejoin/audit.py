"""Execute the learned check and exact query memoization on the same real branch."""

from .learn import *
from operator import eq, ge
from time import perf_counter_ns


@lru_cache(None)
def compiled(bits):
    # Lower only comparisons actually produced by the model. Map joint ranks
    # back to raw values. The shadow evaluator checks this translation.
    slots = dict(
        point="point", score="ceiling", best="paid", next="proposal", last="latest"
    )
    terms = []
    for j, fn in enumerate(predicates().values()):
        if not bits >> j & 1:
            continue
        e = fn.body[0].value
        if len(e.ops) != 1:
            raise ValueError("shape")
        op = {ast.Eq: eq, ast.GtE: ge}[type(e.ops[0])]
        field = slots[e.left.id[:-1]]
        if e.left.id[-1] != "A" or e.comparators[0].id != e.left.id[:-1] + "B":
            raise ValueError("scope")
        terms.append((field, op))
    return terms


def same(bits, x, y):
    return all(op(getattr(x, k), getattr(y, k)) for k, op in compiled(bits))


def origin(f, reference, prior):
    paid = reference["obs"][:14]
    return (*initial(f, paid, prior), max(-y for y, x in paid))


def verify(f, task, ref, init, forced, bits, cache):
    # Given the paid shared prefix and a completed reference, only the alternate
    # suffix needs executing. Do not use the reference result to choose when to exit.
    task.reset()
    m, q, best = init
    diff_seen = False
    calls = 0
    if cache:
        stored = dict(zip(ref["queries"], ref["obs"][14:], strict=True))
    for t in range(4):
        if t == 0 and forced is not None:
            q = [v / 200 for v in forced]
        key = tuple(q)
        diff_seen |= key != ref["queries"][t]
        if cache and key in stored:
            y, x = stored[key]
        else:
            y, x = task.buy(q)
            calls += 1
            if cache:
                stored[key] = (y, x)
        best = max(best, -y)
        if t == 3:
            return best, calls, 0
        m, q = advance(f, t + 14, m, -y, x)
        if (
            bits
            and diff_seen
            and same(bits, ref["states"][t], Visit(m[0], m[1], best, q, -y))
        ):
            return ref["states"][-1].paid, calls, 3 - t


MODES = {
    "replay": (False, False),
    "memo": (False, True),
    "learned": (True, False),
    "both": (True, True),
}


def audit(f, r, ref, alt, prior, forced, study, timing=None):
    bits = study["frozen"]["selected"]
    c = Counter(n=1)
    z = pair(ref, alt, "shadow")
    c["diverged"] += int(z["first"] < 4)
    c["effect"] += int(bool(z["sign"]))
    c["eligible"] += int(bool(z["events"]))
    c["paths_only"] += int(z["first"] < 4 and not z["sign"])
    events = compressed([z])
    for label, key in (("pilot", study["initial"]["selected"]), ("frozen", bits)):
        _, s, e, w = verdict(events, key)["stats"]
        c.update({label + "_stop": s, label + "_error": e, label + "_avoid": w})
    for name, fn in [("model", first()["stop0"][1]), ("one", first()["stop3"][1])]:
        n, s, e, w = probe(fn, [z])
        c.update({name + "_stop": s, name + "_error": e, name + "_avoid": w})
    c["paid_only_error"] += int(
        bool(z["sign"]) and any(a[2] == b[2] for a, b, t in z["events"])
    )
    c["strict"] += int(any(a[:3] == b[:3] for a, b, t in z["events"]))
    c["late"] += int(
        c["frozen_stop"]
        and c["frozen_avoid"] < max((v[-1] for v in z["events"]), default=0)
    )
    finish = alt["states"][-1].paid
    init = origin(f, ref, prior)
    for mode, (shortcut, memo) in MODES.items():
        y, calls, skip = verify(
            f, r[3], ref, init, forced, bits if shortcut else 0, memo
        )
        c[mode + "_calls"] += calls
        c[mode + "_wrong"] += int(y != finish)
        if skip != (c["frozen_avoid"] if shortcut else 0):
            raise ValueError("interpreter mismatch")
        if not shortcut and y != finish:
            raise ValueError("replay mismatch")
    if timing is not None:
        # Rotate executions. Timing does not enter a prompt, rule or decision.
        modes = list(MODES)
        for j in range(4):
            for k in modes[j:] + modes[:j]:
                stop, memo = MODES[k]
                t = perf_counter_ns()
                verify(f, r[3], ref, init, forced, bits if stop else 0, memo)
                timing[k] += perf_counter_ns() - t
            timing["n"] += 1
    return c


def challenged(f, r, prior, study, timing=None):
    a = rollout(f, r, prior)
    records = {}
    for k, fn in programs().items():
        q = vector(fn, rankvec(a["queries"][0]))
        b = rollout(f, r, prior, (0, q))
        records[k] = audit(
            f,
            r,
            a,
            b,
            prior,
            q,
            study,
            timing if k == study["policy"]["selected"] else None,
        )
    pay = [-y for y, x in a["obs"]] + [prior[1]]
    for k in ("initial", "chosen"):
        i, j = study["literal"][k]
        m, n = [prior[0], pay[i]], [prior[0], pay[j]]
        records[k] = audit(
            f,
            r,
            rollout(f, r, m),
            rollout(f, r, n),
            n,
            None,
            study,
            timing if k == "chosen" else None,
        )
    return records
