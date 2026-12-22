"""Prequential training. Induce an auxiliary objective from matched changes of environment."""

from .evolve import *
from collections import Counter
from ..resolve42.learn import leaves


def effect(r, k):
    return cmp(r["score"][k], r["score"][r["q"] * 5])


def probes(r):
    # Enumerate and orient statistics automatically from every scalar and vector in the receipt.
    out = {}
    for key in sorted(r["counts"][0]):
        a = np.array([c[key] for c in r["counts"]])
        if a.ndim == 1:
            out[key] = np.repeat(a, 4)
        else:
            for f in (np.min, np.max, np.sum):
                out[key + "." + f.__name__] = np.repeat(f(a, axis=1), 4)
            out[key + ".own"] = a.reshape(-1)
    out["replacements"] = np.array(r["fallback"])
    out["rank"] = np.array(r["score"])
    return out


def learn_test(rows):
    # Can a statistic order intermediate actions that will still work under a different prefix?
    peers = {tuple(r["idx"]): i for i, r in enumerate(rows)}
    alts = []
    groups = []
    for r in rows:
        k = r["idx"].copy()
        k[7 if k[0] else 5] ^= 1
        alts.append(peers[tuple(k)])
        groups.append(k[0] * 2 + k[7])
    cols = [probes(r) for r in rows]
    z = np.array([[effect(rows[j], i) for i in range(16)] for j in alts])
    # Compare the same continuation j for all six pairs of earlier actions.
    a, b = np.triu_indices(4, 1)

    def contrasts(v):
        q = np.asarray(v).reshape(-1, 4, 4)
        return np.sign(q[:, a, :] - q[:, b, :])

    y = contrasts(z)
    groups = np.array(groups)
    tests = []
    for key in sorted(cols[0]):
        vals = np.array([c[key] for c in cols])
        xy = contrasts(vals) * y
        for sg in (1, -1):
            checks = []
            for g in sorted(set(groups.tolist())):
                p = xy[groups == g] * sg
                checks.append(
                    [int((p == 1).sum()), int((p == -1).sum()), int((p == 0).sum())]
                )
            tests.append(dict(field=key, sign=sg, by=checks))

    def reward(t):
        f = [(w - l) * 1000000 // (w + l + d) for w, l, d in t["by"]]
        return (min(f), sum(f))

    best = max(tests, key=reward)
    key = best["field"]
    x = contrasts([c[key] for c in cols]) * best["sign"]
    flaws = np.argwhere((x * y) < 0)
    fail = None
    if len(flaws):
        i, k, j = map(int, flaws[0])
        fail = dict(
            origin=rows[i]["idx"],
            rival=rows[alts[i]]["idx"],
            actions=[int(a[k]), int(b[k])],
            continuation=j,
            expected=int(x[i, k, j]),
            observed=int(y[i, k, j]),
        )
    bonus = np.zeros_like(z)
    for i, c in enumerate(cols):
        t = c[key].reshape(4, 4)
        bonus[i] = best["sign"] * np.sign(t[:, None, :] - t[None, :, :]).sum(
            axis=1
        ).reshape(-1)
    return dict(selected=best, counterexample=fail, candidates=tests), bonus


def fit43(X, Y, cols):
    # Shallow policy forest. Leaves predict a two-action plan. Integer comparisons on every split.
    rng = random.Random(431985)
    forest = []
    for it in range(13):
        eligible = rng.sample(cols, min(len(cols), 7 + it % 5))
        minimum = max(20, len(X) // (22 + it % 4 * 9))

        def grow(ids, depth):
            pay = Y[ids]
            v = pay.sum(axis=0)
            k = int(v.argmax())
            if depth == 0 or len(ids) < minimum * 2:
                return k
            current = int(v[k])
            rule = None
            for j in eligible:
                u = X[ids, j]
                order = np.argsort(u, kind="stable")
                t = u[order]
                s = np.flatnonzero(t[1:] != t[:-1])
                s = s[(s >= minimum - 1) & (s < len(ids) - minimum)]
                if not len(s):
                    continue
                left = np.cumsum(pay[order], axis=0)[s]
                gain = left.max(axis=1) + (v - left).max(axis=1)
                loc = int(gain.argmax())
                if gain[loc] > current:
                    current = int(gain[loc])
                    rule = (j, int(t[s[loc]]))
            if not rule:
                return k
            j, c = rule
            mask = X[ids, j] <= c
            return [j, c, grow(ids[mask], depth - 1), grow(ids[~mask], depth - 1)]

        forest.append(grow(np.arange(len(X)), 3 + it % 3))
    return forest


def select43(f, x, omit=-1):
    votes = Counter(descend(t, x, omit) for t in f)
    return max(range(16), key=lambda k: votes[k])


def update(folder):
    R = list(cases(folder))
    g = read(HERE / "genes.json")
    F = read(folder / "features.json")
    assert digest(F) == read(HERE / "matrix.json")["sha"] and len(F) == len(R)
    cols = list(range(len(g["columns"])))
    no = [j for j in cols if not g["genes"][g["columns"][j]]["model"]]
    x = np.array([f + [r["progress"]] for r, f in zip(R, F)], dtype=np.int64)
    blocks = np.array([1 + r["idx"][3] % 4 if r["idx"][0] else 0 for r in R])
    log = []
    past = []
    error = []
    for stage in range(5):
        train = np.flatnonzero(blocks <= stage)
        test = np.flatnonzero(blocks == stage + 1)
        data = [R[i] for i in train]
        stats, bonus = learn_test(data)
        score = np.array([r["score"] for r in data])
        target = score + 16 * np.sign(
            score - np.array([r["score"][r["q"] * 5] for r in data])[:, None]
        )
        models = {}
        models["self"] = fit43(x[train], target + 6 * bonus, cols)
        if stage == 4:
            models["outcome"] = fit43(x[train], target, cols)
            models["progress"] = fit43(x[train], target + 6 * bonus, [len(cols)])
            models["removed"] = fit43(x[train], target + 6 * bonus, no)
        used = sorted(set(j for t in models["self"] for j in leaves(t)))
        # A separate, explicitly hand-defined criterion for option training.
        if stage == 4:
            b = np.array([[c["options"] for c in r["counts"]] for r in data])
            models["future"] = fit43(
                x[train], target + np.repeat(b, 4, axis=1) * 18, cols
            )
        # The gate only sees errors of earlier predictions made on unseen groups.
        gate = (
            fit43(
                x[past], np.column_stack((np.zeros(len(error), dtype=int), error)), cols
            )
            if past
            else [0]
        )

        # Mutate each active split and search for a refutation on the just revealed block.
        def trace(j):
            actions = [select43(models["self"], x[i], j) for i in test]
            return actions, [effect(R[i], k) for i, k in zip(test, actions)]

        act, net = trace(-1)
        attacks = []
        if len(test):
            for j in used:
                alt, u = trace(j)
                worse = [i for i, (p, q) in enumerate(zip(net, u)) if q > p]
                attacks.append(
                    dict(
                        column=j,
                        changed=sum(a != b for a, b in zip(alt, act)),
                        repairs=len(worse),
                        damage=sum(a > b for a, b in zip(net, u)),
                        net=sum(u) - sum(net),
                        witness=(R[test[worse[0]]]["idx"] if worse else None),
                    )
                )
        record = dict(
            stage=stage,
            trained=len(train),
            new=len(test),
            prequential=[net.count(s) for s in (1, -1, 0)],
            used=used,
            hypothesis=stats,
            attacks=attacks,
            models=models,
        )
        delivered = [v if select43(gate, x[i]) else 0 for v, i in zip(net, test)]
        record.update(
            gate=gate,
            enabled=sum(select43(gate, x[i]) for i in test),
            gated=[delivered.count(s) for s in (1, -1, 0)],
        )
        past.extend(test.tolist())
        error.extend(net)
        log.append(record)
        print(
            "FIT",
            stage,
            len(train),
            stats["selected"],
            record["prequential"],
            flush=True,
        )
    # Hold one attack fixed for prospective testing.
    damage = Counter()
    for r in log[:-1]:
        for c in r["attacks"]:
            damage[c["column"]] += c["net"]
    best = max(log[-1]["used"], key=lambda j: damage[j])
    put(HERE / "weights.json", dict(stages=log, attack=best, train_repair=damage[best]))


if __name__ == "__main__":
    update(Path(sys.argv[1]))
