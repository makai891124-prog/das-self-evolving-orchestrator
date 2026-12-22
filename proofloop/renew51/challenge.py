"""Generate a competing decision tree from missed non-substitutable histories."""

from .learn import *


def stress(rows, baseline):
    X, L, Y, D = t.arrays(rows)
    # Domains and scores are forbidden inputs at execution. Use them only
    # to find supervision on cases where an entire action family is essential.
    stage = np.array([r["stage"] for r in rows])
    best = Y.reshape(-1, 3, 7).min(2)
    alt = np.array([min(z["old"]) for z in rows])
    strict = (Y == Y.min(1)[:, None]) & (Y < alt[:, None])
    unique = strict & (strict.sum(1) == 1)[:, None]
    need = unique & (
        (stage > stage[:, :1]).repeat(7, axis=1) | (np.arange(21) % 7 == 2)
    )
    n = need.sum()
    weight = max(1, int(np.sqrt(len(rows) / max(1, n))))
    base = t.gain(Y) + np.sign(
        Y[np.arange(len(rows)), (X[:, 4] <= 0).astype(int), None] - Y
    )
    reward = base + weight * need
    late = []
    idx = []
    for i in range(3):
        u = t.tree(L[:, i], reward[:, 7 * i : 7 * i + 7], 2, range(L.shape[-1]))
        late.append(u)
        idx.append([i * 7 + t.decision(u, x) for x in L[:, i]])
    achieved = np.take_along_axis(base, np.array(idx).T, 1)
    credit = achieved + weight * need.reshape(-1, 3, 7).any(2)
    gate = t.tree(X, credit, 2, range(X.shape[1]))
    repair = dict(early=gate, late=late)
    chosen = np.array([t.pick(repair, row) for row in rows])
    previous = np.array([t.pick(baseline, row) for row in rows])
    audit = dict(
        n=int(n),
        weight=weight,
        baseline=int(need[np.arange(len(rows)), previous].sum()),
        repaired=int(need[np.arange(len(rows)), chosen].sum()),
        safety=int(
            np.sign(
                Y[np.arange(len(rows)), previous] - Y[np.arange(len(rows)), chosen]
            ).sum()
        ),
    )
    return repair, audit


def update(path):
    log = t.read(HOME / "models.json")
    rows = []
    for k, part in enumerate(stream(path)):
        rows += part
        record = log[k]
        if k:
            record["exception_test"] = evaluate(
                log[k - 1]["models"]["exception"], part, log[k - 1]["rival"]
            )
        repair, score = stress(rows, record["models"][record["selected"]])
        record["models"]["exception"] = repair
        record["models"]["exception_first"] = dict(
            early=repair["early"], late=record["models"][record["selected"]]["late"]
        )
        record["models"]["exception_last"] = dict(
            early=record["models"][record["selected"]]["early"], late=repair["late"]
        )
        record["extra"] = score
        print("EXCEPTION51", k, score, repair, flush=True)
    t.put(HOME / "candidates.json", log)


if __name__ == "__main__":
    update(Path(sys.argv[1]))
