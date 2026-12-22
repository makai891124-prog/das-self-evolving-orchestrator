"""Backward induction on the original paid path. The return from waiting includes later learned choices."""

from .learn import *


def policy_action(model, x, attack=-1):
    f = model.get(str(x[0]))
    if f is None:
        return 0
    j, z, low, high = f
    return low if (x[j] <= z) != (j == attack) else high


def route(model, states, attack=-1):
    for i, z in enumerate(states):
        a = policy_action(model, z, attack)
        if a:
            return i, a
    return len(states), 0


def stump(X, Y, C):
    # Optimize at most one binary split for each remaining horizon. The horizon boundaries are observed.
    # On equal return, continuing the original plan and retaining the next choice has priority.
    allv = Y.sum(axis=0)
    k = int(allv.argmax())
    best = int(allv[k])
    rule = None if k == 0 else [0, 0, k, k]
    floor = max(2, math.isqrt(len(X)))
    for j in C:
        x = X[:, j]
        o = np.argsort(x, kind="stable")
        xx = x[o]
        cuts = np.flatnonzero(xx[1:] > xx[:-1])
        cuts = cuts[(cuts >= floor - 1) & (cuts < len(x) - floor)]
        if not len(cuts):
            continue
        a = np.cumsum(Y[o], axis=0)[cuts]
        b = allv - a
        rewards = a.max(axis=1) + b.max(axis=1)
        s = int(rewards.argmax())
        if int(rewards[s]) > best:
            best = int(rewards[s])
            rule = [j, int(xx[cuts[s]]), int(a[s].argmax()), int(b[s].argmax())]
    return rule, best - int(allv[0])


def induce(records, scope):
    out = {}
    gains = {}
    returns = np.zeros(len(records), dtype=int)
    for tail in range(1, 1 + max(len(d["rows"]) for d in records)):
        ids = np.array([i for i, d in enumerate(records) if len(d["rows"]) >= tail])
        rows = [records[i]["rows"][-tail] for i in ids]
        X = np.array([r["x"] for r in rows], dtype=np.int64)
        assert np.all(X[:, 0] == tail)
        A = np.array([r["u"][: (5 if scope == "plain" else 7)] for r in rows])
        y = np.column_stack([returns[ids], np.sign(A - A[:, 0, None])])
        rule, gain = stump(X, y, range(DYNAMIC if scope == "clock" else X.shape[1]))
        if rule:
            out[str(tail)] = rule
            j, z, l, h = rule
            action = np.where(X[:, j] <= z, l, h)
            returns[ids] = y[np.arange(len(ids)), action]
        gains[str(tail)] = gain
    assert sum(gains.values()) == int(returns.sum())
    return out, gains


def decision(r, model, j=-1):
    t, a = route(model, [p["x"] for p in r["rows"]], j)
    return [t, a, payoff(r["rows"][t], a) if a else 0]


def audit(records, model, j=-1):
    z = [decision(r, model, j) for r in records]
    return dict(
        score=archive.count(v for _, _, v in z),
        changed=sum(a >= 2 for t, a, v in z),
        late=sum(t > 0 and a >= 2 for t, a, v in z),
        undo=sum(t > 0 and a >= 6 for t, a, v in z),
    )


def learn(records, initial):
    changes = [t for t, a, n in initial["prior"] if a >= 2]
    old = dict(changes=len(changes), late=sum(t > 0 for t in changes))
    hist = []
    seen = []
    attacks = Counter()
    models = {name: {} for name in ["full", "plain", "clock"]}
    for k in range(5):
        batch = [r for r in records if split(r) == k]
        before = {s: audit(batch, m) for s, m in models.items()}
        mutations = []
        orig = [decision(r, models["full"]) for r in batch]
        for j in sorted(set(m[0] for m in models["full"].values())):
            alt = [decision(r, models["full"], j) for r in batch]
            delta = archive.count(v.cmp(q[2], p[2]) for p, q in zip(orig, alt))
            attacks[j] += archive.net(delta)
            mutations.append(
                dict(
                    field=j,
                    score=delta,
                    counterexample=next(
                        (
                            [r["idx"], a, b]
                            for r, a, b in zip(batch, orig, alt)
                            if a[2] < b[2]
                        ),
                        None,
                    ),
                )
            )
        seen += batch
        totals = {}
        for name in models:
            models[name], totals[name] = induce(seen, name)
        hist.append(
            dict(
                stage=k,
                n=len(seen),
                before=before,
                models=models.copy(),
                improvement=totals,
                attacks=mutations,
            )
        )
        print("BACKUP44", k, len(seen), before["full"], flush=True)
    curr = sorted(set(m[0] for m in models["full"].values()))
    j = max(curr, key=lambda h: attacks[h]) if curr else -1
    draws = [decision(r, models["full"])[:2] + [len(r["rows"])] for r in records]
    return dict(
        stages=hist,
        column=j,
        repair=attacks[j],
        old=old,
        prior=draws,
        fit=audit(records, models["full"]),
    )


if __name__ == "__main__":
    data = read(HERE / "training.json")
    put(HERE / "backward.json", learn(data, read(HERE / "weights.json")))
