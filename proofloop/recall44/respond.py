"""Self-audit of delayed decisions. Learn conditional stopping rules under matched withdrawals."""

from .recover import *


def mutable(rows):
    # Vary a row within an episode, then vary the episode keeping elapsed and remaining time fixed.
    across = Counter()
    for r in rows:
        a = np.array([q["x"] for q in r["rows"]])
        across.update(np.flatnonzero(np.ptp(a, axis=0) > 0).tolist())
    by = {}
    for d in rows:
        for j, r in enumerate(d["rows"]):
            by.setdefault((len(d["rows"]), j), []).append(r["x"])
    inside = set()
    for a in by.values():
        inside.update(np.flatnonzero(np.ptp(np.array(a), axis=0) > 0).tolist())
    return sorted(inside & set(across))


def challenge(X, Y, C, groups):
    # Candidate must survive replacement of the upstream prefix and reversal of encoding in development.
    # Acts include locking the source plan, using an ordinary law and changing the active trial buffer.
    best = (0, 0)
    selected = None
    test = None
    across = [g for g in sorted(set(groups))]
    for j in C:
        o = np.argsort(X[:, j], kind="stable")
        z = X[o, j]
        ids = np.flatnonzero(z[1:] != z[:-1])
        if not len(ids):
            continue
        low = []
        high = []
        for g in across:
            a = np.cumsum(Y[o] * (groups[o, None] == g), axis=0)
            low.append(a[ids])
            high.append(a[-1] - a[ids])
        for level, values in enumerate([np.array(low), np.array(high)]):
            worst = values.min(axis=0)
            gain = values.sum(axis=0)
            key = worst * (2 * len(X) + 1) + gain
            idx, k = np.unravel_index(key.argmax(), key.shape)
            result = (int(worst[idx, k]), int(gain[idx, k]))
            if result > best:
                best = result
                selected = [
                    j,
                    int(z[ids[idx]]),
                    int(k) if not level else 0,
                    int(k) if level else 0,
                ]
                test = values[:, idx, k].tolist()
    return selected, test


def response(records, cols, visible):
    models = {}
    scores = {}
    values = np.zeros(len(records), dtype=int)
    strata = np.array([2 * int(r["idx"][1][-1]) + r["idx"][-1] for r in records])
    for t in range(1, 1 + max(len(r["rows"]) for r in records)):
        ids = np.array([j for j, r in enumerate(records) if len(r["rows"]) >= t])
        state = [records[i]["rows"][-t] for i in ids]
        X = np.array([s["x"] for s in state])
        u = np.array([s["u"][: 5 if visible else 7] for s in state])
        y = np.column_stack((values[ids], np.sign(u - u[:, 0, None])))
        rule, benefit = challenge(X, y - values[ids, None], cols, strata[ids])
        if rule:
            models[str(t)] = rule
            scores[str(t)] = benefit
            j, z, a, b = rule
            values[ids] = y[np.arange(len(ids)), np.where(X[:, j] <= z, a, b)]
    assert values.sum() == sum(sum(x) for x in scores.values())
    return models, scores


def bootstrap(data):
    prev = read(HERE / "backward.json")
    seen = []
    log = []
    found = {k: {} for k in ("full", "plain")}
    harm = Counter()
    for k in range(5):
        batch = [r for r in data if split(r) == k]
        before = {key: audit(batch, m) for key, m in found.items()}
        probes = []
        ref = [decision(r, found["full"]) for r in batch]
        for j in sorted({rule[0] for rule in found["full"].values()}):
            alt = [decision(r, found["full"], j) for r in batch]
            repairs = archive.count(v.cmp(b[2], a[2]) for a, b in zip(ref, alt))
            harm[j] += archive.net(repairs)
            probes.append(
                dict(
                    field=j,
                    change=repairs,
                    witness=next(
                        (
                            [r["idx"], a, b]
                            for r, a, b in zip(batch, ref, alt)
                            if b[2] > a[2]
                        ),
                        None,
                    ),
                )
            )
        seen += batch
        cols = mutable(seen)
        stats = {}
        for key in found:
            found[key], stats[key] = response(seen, cols, key == "plain")
        log.append(
            dict(
                n=len(seen),
                cols=cols,
                before=before,
                found=found.copy(),
                gain=stats,
                probes=probes,
            )
        )
        print("RESPOND44", k, len(seen), before, flush=True)
    chosen = sorted({rule[0] for rule in found["full"].values()})
    field = max(chosen, key=lambda j: harm[j]) if chosen else -1
    used = {r[0] for r in prev["stages"][-1]["models"]["full"].values()}
    replay = [decision(r, found["full"])[:2] + [len(r["rows"])] for r in seen]
    return dict(
        previous_live=sorted(used & set(cols)),
        rounds=log,
        fit=audit(data, found["full"]),
        attack=field,
        repair=harm[field],
        draws=replay,
    )


if __name__ == "__main__":
    put(HERE / "response.json", bootstrap(read(HERE / "training.json")))
