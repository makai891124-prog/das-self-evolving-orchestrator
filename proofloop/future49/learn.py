"""Learn both an experiment and a data-dependent way to defeat its use."""

from .tree import *
from .council import c
from collections import Counter


@lru_cache(None)
def sources():
    return [item["src"] for item in read(HERE / "signals.json")["programs"]]


@lru_cache(50000)
def bits(z):
    r, p = z[:3], z[3:]
    out = [int(r[2] < t) for t in r[:2] + p[:3]]
    out.extend(int(r[2] <= t) for t in r[:2] + p[:3])
    out += [int(r[2] <= k) for k in (1, 3, 7, 15, 31)]
    out += [c.execute(src, r, p) for src in sources()]
    assert set(out) <= {0, 1}
    return tuple(out)


def grid(rows):
    scores = np.asarray([z["scores"] for z in rows], np.int16).reshape(-1, 16, 8)
    moves = np.asarray([z["moves"] for z in rows], np.int16).reshape(-1, 16, 8)
    seen = np.asarray([[bits(tuple(s)) for s in z["obs"]] for z in rows], np.int16)
    attr = np.array([z["x"] for z in rows], np.int64)
    return scores, moves, seen, attr


def groups(rows):
    return np.array(
        [z["id"][-1] * len(DOMAINS) + DOMAINS.index(z["id"][1]) for z in rows]
    )


DOMAINS = tuple(panels48.SIZES) + ("mst",)
D = len(DOMAINS)


def stats(rows, data):
    # For each experiment, each feedback condition and each pair of continuations,
    # aggregate margins against 000, constant 0, constant 1 and paid distinctness.
    Y, M, B, _ = data
    G = groups(rows)
    out = np.zeros((3 * D, 4, 16, B.shape[-1], 8, 8), np.int32)
    for g in np.unique(G):
        ids = G == g
        y = Y[ids]
        m = M[ids]
        signal = B[ids].transpose(1, 2, 0).astype(np.float64)

        def collect(t):
            return signal @ t.swapaxes(0, 1).astype(np.float64)

        baseline = np.sign(y[:, 0, 0, None, None] - y)
        one = collect(baseline)
        zero = baseline.sum(0)[:, None, :] - one
        duel = np.sign(y[:, :, :, None] - y[:, :, None, :])
        b = collect(duel.reshape(len(y), 16, 64)).reshape(16, -1, 8, 8)
        out[g, 0] = zero[:, :, :, None] + one[:, :, None, :]
        out[g, 1] = b
        out[g, 2] = b - duel.sum(0)[:, None]
        out[g, 3] = (m[:, :, :, None] != m[:, :, None, :]).sum(0)[:, None]
    return out


def choices(out):
    totals = out.reshape(3, D, 4, -1)
    # Delete up to two most helpful families independently for each comparison.
    worst = (totals.sum(1) - np.maximum(np.sort(totals, axis=1)[:, -2:], 0).sum(1)).min(
        0
    )
    pooled = totals.sum((0, 1))
    slots = np.indices(out.shape[2:]).reshape(4, -1)
    stage, signal, left, right = slots
    mobile = left != right
    lower = worst[:3].min(0)
    information = worst[1:3].min(0)
    gain = worst[0]
    total = pooled[:3].min(0)

    def best(mask, *args):
        ids = np.flatnonzero(mask)
        for a in args:
            ids = ids[a[ids] == a[ids].max()]
        return slots[:, ids[0]].tolist()

    def choose(mask):
        return best(mask & mobile, lower, information, gain, total, pooled[0])

    return dict(
        robust=choose(mobile),
        fixed=best(~mobile, gain, pooled[0]),
        pooled=best(mobile, total, pooled[0]),
        greedy=best(mobile, pooled[0], total),
        many=best(mobile, pooled[3], pooled[0]),
        untouched=choose(stage < 4),
        human=choose(signal < 15),
        proposal=choose(signal >= 15),
        reserved=choose((left >= 4) | (right >= 4)),
        fresh=choose((left < 4) & (right < 4)),
    )


def plan_values(model, data):
    Y, M, B, _ = data
    ab, s, l, r = model
    q = B[:, ab, s]
    result = Y[np.arange(len(Y)), ab, np.where(q, r, l)]
    return np.stack([result, Y[:, ab, l], Y[:, ab, r], Y[:, 0, 0]], 1)


def gate(rows, model, fix, data):
    # Learn a decision at step 51. A gate can disable the whole experiment.
    T = plan_values(model, data)
    F = plan_values(fix, data)[:, 0]
    advantage = np.sign(np.column_stack([F, T[:, 1:]]) - T[:, 0, None])
    X = data[-1]
    g = groups(rows)
    options = []
    for k in range(X.shape[1]):
        lo = np.unique(X[:, k])
        for t in (
            lo[:-1]
            if len(lo) <= 9
            else np.unique(
                np.quantile(X[:, k], [0.1, 0.25, 0.5, 0.75, 0.9], method="lower")
            )
        ):
            options.append((k, int(t)))
    Q = np.column_stack([np.ones(len(rows), bool)] + [X[:, k] > t for k, t in options])
    Q = np.hstack([Q, ~Q])
    evidence = np.zeros((3 * D, 4, Q.shape[1]), np.int32)
    for j in np.unique(g):
        idx = g == j
        evidence[j] = advantage[idx].T.astype(float) @ Q[idx].astype(float)
    src = evidence.reshape(3, D, 4, -1)
    worst = (src.sum(1) - np.maximum(np.sort(src, axis=1)[:, -2:], 0).sum(1)).min(0)
    # If a constant gate wins, keep it. No minimum uptake.
    pooled = src.sum((0, 1))
    i = max(
        range(Q.shape[1]),
        key=lambda i: (
            int(worst[:, i].min()),
            int(worst[0, i]),
            int(pooled[:, i].min()),
            int(pooled[0, i]),
            -i,
        ),
    )
    rev, j = divmod(i, len(options) + 1)
    test = [-1, 0] if j == 0 else list(options[j - 1])
    return test + [rev], dict(
        rows=int(Q[:, i].sum()),
        worst=worst[:, i].tolist(),
        pooled=pooled[:, i].tolist(),
    )


def on(test, x):
    k, t, rev = test
    return (k < 0 or x[k] > t) != bool(rev)


def select(obj, x):
    return obj["models"]["robust" if on(obj["gate"], x) else "fixed"]


def predict(plan, observed):
    j, s, l, r = plan
    return 8 * j + (r if bits(tuple(observed))[s] else l)


def evaluate(obj, rows):
    results = []
    for z in rows:
        plan = select(obj, z["x"])
        j, s, l, r = plan
        y = z["scores"]
        a = predict(plan, z["obs"][j])
        fixed = obj["models"]["fixed"]
        results.append(
            [
                int(y[a] < y[q]) - int(y[a] > y[q])
                for q in (0, 8 * j + l, 8 * j + r, 8 * fixed[0] + fixed[2])
            ]
        )
    return np.array(results).sum(0).tolist()


def update(allrows):
    log = []
    cumul = 0
    past = []
    for wv in sorted(set(z["id"][0] for z in allrows)):
        rows = [z for z in allrows if z["id"][0] == wv]
        pre = evaluate(log[-1], rows) if log else []
        cumul = cumul + stats(rows, grid(rows))
        past += rows
        models = choices(cumul)
        question, rev = gate(past, models["robust"], models["fixed"], grid(past))
        item = dict(
            wave=wv, n=len(rows), models=models, gate=question, pre=pre, audit=rev
        )
        log.append(item)
        print(
            "ROUTE49",
            wv,
            len(rows),
            pre,
            question,
            models["robust"],
            models["fixed"],
            rev,
            flush=True,
        )
    return log


if __name__ == "__main__":
    put(HERE / "updates.json", update(list(history(Path(sys.argv[1])))))
