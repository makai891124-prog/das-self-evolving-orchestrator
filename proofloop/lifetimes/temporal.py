"""Compose existing counterfactual judges with observable records and paid rechecks."""

from .adapt import *


def recheck(f, row, packet):
    # Pay for the old record with the first of the four remaining calls.
    tag, name, off, task, d, rev = row
    paid, _ = start(task, d, rev)
    m = []
    path = []
    for t in range(17):
        y, x = paid[t]
        m, q, _ = step(f, rankvec(x), scalar(y), t, m)
        if t >= 13:
            v, z = task.buy(q if t != 13 else [k / 200 for k in packet])
            paid.append((v, z))
            path.append(tuple(round(k, 8) for k in z))
    return dict(loss=task.finish(paid), path=path)


def ticket(run, rule):
    return representative(run["Y"], rule)


def expose(f, row, prior, cold, rule, critics):
    j = ticket(prior, rule)
    x, y = prior["X"][j], prior["Y"][j]
    checked = recheck(f, row, x)
    prev = flags(prior, critics)
    X, Y = cold["X"][:14], cold["Y"][:14]
    for pos in [0, 14]:
        for key, fn in critics.items():
            prev[key + "_" + str(pos)] = bool(
                interpret(fn, X[:pos] + [x] + X[pos:], Y[:pos] + [y] + Y[pos:])
            )
    return checked, prev


def plans(keys):
    for a in range(3):
        yield "", a, a
    for k in keys:
        for a, b in product(range(3), repeat=2):
            if a != b:
                yield k, a, b


def decide(plan, signals):
    k, a, b = plan
    return b if k and signals[k] else a


def learn(cache):
    f, _, _, _ = policies()
    rule = read(HOME / "plan.json")["rule"]["chosen"]
    xy = tables(cache, PANELS29, read(ROOT29 / "tables.json")["sources"])[1]
    critics = tests()
    dataset = []
    for tag in ("tables", "bbob", "bits"):
        seq = [list(panel(tag, xy, False, False, day)) for day in range(6)]
        for _, day, r, u, v, warm, _ in episode_rows(seq, critics):
            checked, signals = expose(f, r, u, v, rule, critics)
            losses = [q["loss"] for q in (v, warm, checked)]
            utility = [sum(diff(l, z) for z in losses) for l in losses]
            dataset.append((tag, r[1], day, utility, signals))

    def rate(plan, omit=None):
        scores = Counter()
        counts = Counter()
        branch = Counter()
        for tag, name, day, u, s in dataset:
            if tag != omit:
                a = decide(plan, s)
                scores[tag] += u[a]
                counts[tag] += 1
                branch[a] += 1
        return dict(
            by_domain=scores,
            usage=branch,
            macro=round(mean(scores[k] / n for k, n in counts.items()), 8),
        )

    def choose(omit=None, base=False):
        pool = [p for p in plans(dataset[0][-1]) if not base or p[0] == ""]
        return min(pool, key=lambda p: (-rate(p, omit)["macro"], bool(p[0]), p))

    plan = choose()
    base = choose(base=True)
    leave = {}
    for tag in ["tables", "bbob", "bits"]:
        alt = choose(tag)
        leave[tag] = dict(
            rule=alt,
            net=rate(alt)["by_domain"][tag],
            base=rate(choose(tag, True))["by_domain"][tag],
        )
    result = dict(
        selected=plan,
        base=base,
        selected_scores=rate(plan),
        leave=leave,
        plans=[dict(rule=p, **rate(p)) for p in plans(dataset[0][-1])],
    )
    print(plan, base, rate(plan), leave)
    put(HOME / "policy.json", result)


if __name__ == "__main__":
    learn(Path(sys.argv[1]))
