"""Infer a small sufficient witness from input/output pairs. Select carry gates on paired futures."""

from .repair import *


def rule_set():
    return list(product(("score", "clock"), (-1, 1), (-1, 1)))


def representative(Y, rule):
    src, sign, tie = rule
    return max(
        range(len(Y)), key=lambda t: (sign * (Y[t] if src == "score" else t), t * tie)
    )


def witness(writer, X, Y, rule):
    j = representative(Y, rule)
    return interpret(writer, X[j], Y[j], [])[0]


def policies():
    d = read(HOME / "fixed.json")
    p = read(HOME / "correction.json")
    w, a = pair(read(HOME / "parts.json"), p["leader"])
    return decode(d["source"], "step"), decode(p["sources"]["initial"], "step"), w, a


def synthesize():
    f, bad, w, a = policies()
    todo = rule_set()
    eliminated = []
    count = 0
    for X, Y in arena():
        for x, y, m, q, o, g in observe(f, w, a, X, Y):
            if m != o or q != g:
                raise ValueError("incorrect patch")
            count += 1
            old = len(todo)
            todo = [r for r in todo if witness(w, x, y, r) == o]
            if len(todo) != old:
                eliminated.append(dict(X=x, Y=y, remaining=len(todo)))
    if not todo:
        raise ValueError("not compressible to one event")
    return dict(chosen=todo[0], valid=todo, cases=count, eliminated=eliminated)


def execute30(f, row, m=None, change=None, wipe=False):
    task = row[3]
    buy = task.buy
    log = []

    def track(p):
        y, x = buy(p)
        log.append((rankvec(x), scalar(y)))
        return y, x

    with patch.object(task, "buy", track):
        run = trial(f, row, m, change, wipe)
    if len(log) != 18:
        raise ValueError("budget")
    X, Y = map(list, zip(*log))
    run.update(X=X, Y=Y)
    return run


def tests():
    book = read(HOME / "retry.json")
    return {
        k: decode(v["text"], "suspect") for k, v in book.items() if k.startswith("j")
    }


def flags(row, critics):
    return {
        k: bool(interpret(f, row["X"][:15], row["Y"][:15])) for k, f in critics.items()
    }


def options(signal):
    yield "never", False
    yield "always", True
    for k, v in signal.items():
        yield k, v
        yield "~" + k, not v


def episode_rows(seq, critics):
    f, _, _, _ = policies()
    prior = None
    for day, block in enumerate(seq):
        cold = [execute30(f, row) for row in block]
        if day:
            for u, v, r in zip(prior, cold, block):
                warm = execute30(f, r, u["memory"])
                yield r[0], day, r, u, v, warm, dict(options(flags(u, critics)))
        prior = cold


def calibrate30(cache):
    result = synthesize()
    critics = tests()
    xy = tables(cache, PANELS29, read(ROOT29 / "tables.json")["sources"])[1]
    ledger = defaultdict(lambda: defaultdict(Counter))
    for tag in ("tables", "bbob", "bits"):
        seq = [list(panel(tag, xy, False, False, day)) for day in range(6)]
        for _, day, r, u, v, warm, decisions in episode_rows(seq, critics):
            for k, keep in decisions.items():
                sign = diff(warm["loss"], v["loss"])
                ledger[k][tag].update(
                    n=1,
                    kept=int(keep),
                    net=sign * int(keep),
                    loss=int(keep and sign < 0),
                    miss=int(not keep and sign > 0),
                )

    def order(k):
        v = ledger[k]
        return (
            sum(y["loss"] + y["miss"] for y in v.values()),
            sum(y["kept"] for y in v.values()),
            k,
        )

    chosen = min(ledger, key=order)
    ablated = min(["always", "never"], key=order)
    report = dict(rule=result, records=ledger, gate=chosen, without_judges=ablated)
    print(result, chosen, ablated, [(k, order(k)[:2]) for k in ledger])
    put(HOME / "plan.json", report)


if __name__ == "__main__":
    calibrate30(Path(sys.argv[1]))
