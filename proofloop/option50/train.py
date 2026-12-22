"""Derive an exception to reuse. Learn which part to rebuild and attack the exception."""

from .. import review50 as r
from pathlib import Path
import numpy as np

f = r.f
HOME = Path(__file__).parent


def features(x, a):
    # Compare all ranks in the observation, add equality tests for physical points.
    ranks = x[18:24]
    return (
        list(x)
        + [int(y < z) for y in ranks for z in ranks]
        + [int(t == q) for i, t in enumerate(a) for q in a[:i]]
    )


def decide(rule, x):
    k, t, side, j = rule
    return j if (x[k] > t) == bool(side) else 0


def cases(records):
    data = []
    for rec in records:
        for a in f.b.ARMS:
            z = rec[a]
            data.append((z["id"], features(z["x"], z["a"][:8]), z["y"]))
    return data


def fit(data):
    idx, x, y = zip(*data)
    X = np.array(x)
    Y = np.array(y)
    groups = np.array([r.TAGS.index(z[1]) for z in idx])
    arms = np.array([z[-1] for z in idx])
    tests = [(0, int(X[:, 0].max()), 0)]
    seen = set()
    for k, col in enumerate(X.T):
        for t in np.unique(np.quantile(col, np.arange(0, 1, 0.1), method="lower")):
            for side in (0, 1):
                mask = (col > t) == side
                key = np.packbits(mask).tobytes()
                if key in seen or mask.all() or not mask.any():
                    continue
                seen.add(key)
                tests.append((k, int(t), side))
    gate = np.column_stack([(X[:, k] > t) == s for k, t, s in tests]).astype(float)
    floor = np.minimum(Y[:, 2], Y[:, 8:16].min(1))
    candidates = []
    # All three information interventions compete. Generate attacks using the
    # highest losses and by deleting up to two favorable domains.
    for j in (3, 5, 6):
        gain = np.sign(Y[:, 0] - Y[:, j])
        added = (Y[:, j] < floor).astype(int)
        value = np.sign(Y[:, 2] - Y[:, j])
        per = np.stack(
            [gate.T @ (gain * (groups == a)) for a in range(len(r.TAGS))]
        ).astype(int)
        arm = np.stack([gate.T @ (gain * (arms == a)) for a in range(3)]).astype(int)
        verified = per.sum(0) - np.maximum(0, np.sort(per, axis=0)[-2:]).sum(0)
        rewards = np.stack(
            [
                gate.T @ q
                for q in [
                    gain,
                    added,
                    value,
                    (value < 0).astype(int),
                    (gain < 0).astype(int),
                ]
            ]
        ).astype(int)
        for i, test in enumerate(tests):
            net, extra, late, harm, loss = map(int, rewards[:, i])
            if not extra:
                continue
            worst = int(min(verified[i], arm[:, i].min()))
            record = dict(
                rule=[*test, j],
                robust=worst,
                net=net,
                new=extra,
                late=late,
                loss=loss,
                harm=harm,
                arms=arm[:, i].tolist(),
                delete=int(verified[i]),
            )
            candidates.append(record)

    # Distinguish the empirical frontier of new options from reward.
    # Reject proposals that gain nothing over the prebuilt version.
    def merit(q):
        return (q["robust"], q["delete"], q["net"], q["late"], -q["harm"], q["new"])

    eligible = [z for z in candidates if z["late"] > 0]
    chosen = max(eligible, key=merit)
    capture = max(eligible, key=lambda z: (z["new"], merit(z)))
    leaders = [
        max([z for z in candidates if z["rule"][3] == j], key=merit)
        for j in (3, 5, 6)
        if any(z["rule"][3] == j for z in candidates)
    ]
    return dict(
        n=len(idx),
        tests=len(tests),
        contenders=len(candidates),
        leaders=leaders,
        selected=chosen,
        capture=capture,
        attacks=attack(chosen["rule"], data),
    )


def attack(rule, data):
    # Minimum edit in the gate variable that would reverse the sign on a
    # same-domain pair, and an equal-feature opposite-outcome witness if one exists.
    k, t, s, j = rule
    bins = {}
    outside = inside = None
    for key, x, y in data:
        gain = (y[j] < y[0]) - (y[j] > y[0])
        if not gain:
            continue
        bins.setdefault(key[1], {}).setdefault(gain, {}).setdefault(x[k], key)
        if gain < 0 and decide(rule, x) and not inside:
            inside = key
        if gain > 0 and not decide(rule, x) and not outside:
            outside = key
    pairs = sorted(
        (abs(a - b), i, l, a, b)
        for group in bins.values()
        for a, i in group.get(-1, {}).items()
        for b, l in group.get(1, {}).items()
    )
    return dict(
        mistake=inside,
        miss=outside,
        closest=pairs[:1],
        ties=sum(z[0] == 0 for z in pairs),
    )


def grade(rule, rows):
    return r.record(y[0] - y[decide(rule, x)] for _, x, y in rows)


def rebuild():
    records = list(r.load(f.HERE))
    old = f.read(f.HERE / "models.json")[-1]
    hist = []
    log = []
    for i in range(2):
        rows = cases(
            [
                rec
                for rec in records
                if rec["main"]["id"][0] == i and rec["main"]["id"][2][-1] == "0"
            ]
        )
        prior = grade(log[-1]["selected"]["rule"], rows) if i else None
        hist += rows
        trial = fit(hist)
        trial.update(gene=old["gene"], trees=old["trees"], next_test=prior)
        print("OPTION50", i, trial["selected"], trial["capture"], prior, flush=True)
        log.append(trial)
    return log


if __name__ == "__main__":
    f.put(HOME / "models.json", rebuild())
