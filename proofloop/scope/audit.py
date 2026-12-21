"""Evaluate words as scoped hypotheses. Hold back two independent changes of scope."""

from .weights import *


@lru_cache(None)
def menu():
    trials = streams()
    for k, r in read(HERE / "repair.json")["rounds"].items():
        if k.startswith("probe") and "different" in r:
            trials[k] = dict(variant=k, words=[[1] * n for n in (1, 2, 3)])
    return {**restore(), **trials}


@lru_cache(None)
def edited(k):
    if not k:
        return None
    if k.startswith("alter"):
        return fn(k)
    return decode(read(HERE / "revisions.json")[k]["text"], "alter")


@lru_cache(None)
def critic():
    expr = read(HERE / "compiled.json")["selected"]
    if not expr:
        raise ValueError("no admissible criterion")
    return decode("def reject(A,B):\n return " + expr, "reject")


def mask(a, b):
    return sum(1 << i for i, (x, y) in enumerate(zip(a, b)) if x != y)


def test(row, loc, hidden):
    # The old paid history and the paid suffix are the incumbent evidence.
    n = 3 - row[2]
    baseline = experiment(row, None, [0] * n)
    if baseline[0][-1] != baseline[1][-1]:
        return
    features = conditions(row, baseline)
    checks = {}
    for k, item in menu().items():
        word = item["words"][n - 1]
        a, b = experiment(row, edited(item["variant"]), word)
        judge = reject(critic(), a, b)
        if judge != (a[-1] != b[-1]):
            raise ValueError("judge contradicted")
        checks[k] = [mask(a, b), len(word)]
    extra = None
    if hidden:
        # A cyclic permutation of the very last proposal, and an unmodified longer trajectory.
        turn = decode("def alter(q,t):\n return q[1:]+q[:1]", "alter")
        motion = experiment(row, turn, [0] * (n - 1) + [1])
        limit = max(v for _, v in checks.values()) + 1
        continuation = experiment(row, None, [0] * limit)
        if [v[:n] for v in continuation] != baseline:
            raise ValueError("anticipation")
        extra = dict(shift=mask(*motion), delay=mask(*continuation), limit=limit)
    return dict(
        loc=loc, n=n, x=features, base=mask(*baseline), checks=checks, extra=extra
    )


def cohort(tag, batch, off, cache, source, hidden):
    f = policies()[0]
    count = 0
    rows = []
    for family, u, h, series, _ in source(tag, batch, off, cache):
        p = play(f, h, None, 0, True)[0]
        for j, k, r, a, b, _ in boundaries(f, p, series[0], series[1][1]):
            s = next(cases(a, b), None)
            if s:
                count += 1
                if a["states"][-1].paid == b["states"][-1].paid:
                    row = test((f, r, *s), [family, u, j, k], hidden)
                    if not row:
                        raise ValueError("path replay")
                    rows.append(row)
    return count, rows


def study(tag, cache):
    log = {}
    for batch, off in product([4, 5], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        count, rows = cohort(tag, batch, off, cache, new, False)
        old = read(BASE / (tag + ".json"))[key]["checks"]["stats"]
        if [count, len(rows)] != [old["n"], old["tie"]]:
            raise ValueError("panel changed")
        log[key] = rows
        print(tag, key, len(rows), flush=True)
    put(cache / ("audit_" + tag + ".json"), log)


def broken(row, k):
    m, d = row["checks"][k]
    return bool(m >> (d - 1))


def changed(row):
    return any(broken(row, k) for k in menu())


def bill(row, sequence):
    calls = 0
    for k in sequence:
        calls += 2 * row["checks"][k][1]
        if broken(row, k):
            return calls, True
    return calls, False


def order_probes(rows):
    # Fit an ordering and a candidate early stop set from marginal paid evidence.
    open_cases = list(rows)
    queue = []
    while open_cases:

        def gain(k):
            cases = sum(broken(r, k) for r in open_cases)
            cost = sum(r["checks"][k][1] for r in open_cases)
            return cases * 1000000 // cost

        best = max(menu(), key=gain)
        if gain(best) == 0:
            break
        queue.append(best)
        open_cases = [r for r in open_cases if not broken(r, best)]
    return dict(front=queue, whole=queue + [k for k in menu() if k not in queue])


if __name__ == "__main__":
    study(sys.argv[1], Path(sys.argv[2]))
