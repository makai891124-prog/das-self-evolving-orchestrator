"""On-policy counterfactual policy improvement with one episode per physical history."""

from .discover import *


@lru_cache(None)
def challenge():
    return read(HERE / "edited.json")["challenger"]["src"]


def features(r, law, p, dynamic):
    # Exclude identifiers, objective precision, future outcomes and simulated scores.
    return static(r, law) + list(dynamic) + [invoke(challenge(), tuple(r), tuple(p))]


def decide(stage, x):
    a = stage[0]
    for j, threshold, side, m in stage[1:]:
        if int(x[j] > threshold) == side:
            a = m
    return a


def rollout(row, model, intervention=None):
    node = 0
    seq = []
    states = []
    for t in range(5):
        p, d, edges = row["nodes"][node]
        x = row["columns"][node]
        a = decide(model[t], x)
        if intervention is not None and t == intervention[0]:
            a = intervention[1]
        seq.append(a)
        states.append(x)
        node = edges[a]
    return seq, row["val"][-1 - node], states


def fold_type(row):
    t, k, i, j, a = row["idx"]
    return 2 * int(k[-1]) + a


def propose(rows, model, columns, robust, base):
    # Generate a single conditional rewrite and search for the exact best time, condition and replacement.
    groups = np.array([fold_type(r) for r in rows])
    strata = sorted(set(groups))
    Y0 = np.array([z[1] for z in base])
    winner = (0, 0)
    proposal = None
    for t in range(5):
        X = np.array([p[2][t] for p in base])
        gain = (
            np.array([[rollout(r, model, (t, j))[1] for j in range(4)] for r in rows])
            - Y0[:, None]
        )
        for j in columns:
            x = X[:, j]
            order = np.argsort(x, kind="stable")
            xs = x[order]
            cuts = np.r_[np.flatnonzero(xs[:-1] != xs[1:]), len(x) - 1]
            rewards = []
            for g in strata:
                part = np.cumsum(gain[order] * (groups[order, None] == g), axis=0)
                rewards.append(np.stack([part[cuts], part[-1] - part[cuts]]))
            rewards = np.array(rewards)
            gross = rewards.sum(axis=0)
            floor = rewards.min(axis=0)
            scores = (len(x) * 4 + 1) * floor + gross if robust else gross
            side, u, a = np.unravel_index(scores.argmax(), scores.shape)
            pair = (int(floor[side, u, a]) if robust else 0, int(gross[side, u, a]))
            if pair > winner:
                winner = pair
                proposal = dict(
                    t=t,
                    rule=[j, int(xs[cuts[u]]), int(side), int(a)],
                    gain=pair[1],
                    strata=rewards[:, side, u, a].tolist(),
                )
    return proposal


def close_loop(data, model, cols, robust):
    changes = []
    for _ in range(3):
        ref = [rollout(r, model) for r in data]
        patch = propose(data, model, cols, robust, ref)
        if patch is None:
            break
        model[patch["t"]].append(patch["rule"])
        new = [rollout(r, model)[1] for r in data]
        shift = [y - u[1] for u, y in zip(ref, new)]
        assert sum(shift) == patch["gain"] > 0
        patch.update(
            better=sum(d > 0 for d in shift),
            worse=sum(d < 0 for d in shift),
            example=next((r["idx"] for r, d in zip(data, shift) if d < 0), None),
        )
        changes.append(patch)
    return changes


def reduced(model):
    for t, m in enumerate(model):
        for i in range(1, len(m)):
            alt = deepcopy(model)
            del alt[t][i]
            yield t, i, alt


def pretest(rows, model):
    base = [rollout(r, model) for r in rows]
    report = dict(
        result=counts(z for _, z, _ in base),
        paths=len(set(tuple(a) for a, z, _ in base)),
        reactivate=sum(tuple(a) != closure(a) for a, z, _ in base),
        challenges=[],
    )
    for t, i, alt in reduced(model):
        vals = [rollout(r, alt)[1] for r in rows]
        effects = [v.cmp(y, z) for y, (_, z, _) in zip(vals, base)]
        report["challenges"].append(
            dict(
                t=t,
                index=i,
                removed=model[t][i],
                when_removed=counts(effects),
                witness=next((r["idx"] for r, d in zip(rows, effects) if d > 0), None),
            )
        )
    return report


def grow():
    rows = old_graph()
    A = matrix(rows)
    for r in rows:
        r["columns"] = [features(r["r"], r["law"], p, d) for p, d, e in r["nodes"]]
    width = len(rows[0]["columns"][0])
    fields = dict(
        full=range(width),
        static=range(10),
        unrestricted=range(width),
        without_model=range(width - 1),
    )
    models = {key: [[0] for i in range(5)] for key in fields}
    history = []
    data = []
    totals = np.zeros(1024, dtype=int)
    for k in range(5):
        ids = [i for i, r in enumerate(rows) if fold(r["idx"]) == k]
        arriving = [rows[i] for i in ids]
        prev = {key: pretest(arriving, model) for key, model in models.items()}
        data += arriving
        totals += A[ids].sum(axis=0)
        best = max(range(1024), key=lambda j: (totals[j], -bits(SCHEDULES[j])))
        edits = {}
        for key, model in models.items():
            edits[key] = close_loop(data, model, fields[key], key != "unrestricted")
        history.append(
            dict(
                stage=k,
                n=len(data),
                now=len(ids),
                before=prev,
                edits=edits,
                models=deepcopy(models),
                schedule=list(SCHEDULES[best]),
            )
        )
        print(
            "ROUTE45",
            k,
            len(data),
            {key: p["result"] for key, p in prev.items()},
            edits["full"] and edits["full"][-1],
            flush=True,
        )
    damage = Counter()
    for h in history:
        for c in h["before"]["full"]["challenges"]:
            w, l, _ = c["when_removed"]
            damage[(c["t"], c["index"])] += w - l
    pos = max(damage, key=damage.get) if damage else None
    attack = deepcopy(models["full"])
    if pos:
        del attack[pos[0]][pos[1]]
    draws = [rollout(r, models["full"])[0] for r in data]
    put(
        HERE / "weights.json",
        dict(history=history, attack=attack, removed=pos, draws=draws, width=width),
    )


if __name__ == "__main__":
    grow()
