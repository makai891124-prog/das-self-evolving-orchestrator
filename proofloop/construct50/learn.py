"""Online conditional router. Leaves store paired action preferences."""

from .evolve import *
from collections import Counter


def train(data, depth, allowed):
    X = np.array([r[1] for r in data])
    Y = np.array([r[2] for r in data])
    D = np.array([r[0][1] for r in data])
    F = np.array(sorted(set(D)))
    M = np.sign(Y[:, :1] - Y)

    def grow(I, d):
        per = np.stack([M[I[D[I] == f]].sum(0) for f in F])
        best = np.maximum(0, np.sort(per, axis=0)[-2:]).sum(0)
        net = per.sum(0)
        rank = lambda a: (net[a] - best[a], net[a], -a)
        fallback = max(allowed, key=rank)
        leaf = dict(
            action=int(fallback),
            n=len(I),
            net=net.tolist(),
            excluding=(net - best).tolist(),
        )
        if d == 0 or len(I) < 48:
            return leaf
        winner = rank(fallback) + (0,)
        split = None
        for i, col in enumerate(X[I].T):
            thresholds = np.unique(col)
            if len(thresholds) > 12:
                thresholds = np.unique(
                    np.quantile(col, np.arange(0.1, 1, 0.1), method="lower")
                )
            tests = col[:, None] <= thresholds
            # Counts for both branches of every candidate under domain withdrawal.
            lo = np.stack(
                [tests[D[I] == f].T.astype(float) @ M[I[D[I] == f]] for f in F]
            ).astype(int)
            hi = per[:, None, :] - lo
            sums = lo[:, :, :, None] + hi[:, :, None, :]
            total = sums.sum(0)
            valid = total - np.maximum(0, np.sort(sums, axis=0)[-2:]).sum(0)
            for k, t in enumerate(thresholds):
                if min(tests[:, k].sum(), (~tests[:, k]).sum()) < 18:
                    continue
                for a in allowed:
                    for z in allowed:
                        if a == z:
                            continue
                        candidate = (valid[k, a, z], total[k, a, z], -max(a, z), -i)
                        if candidate > winner:
                            winner = candidate
                            split = i, int(t), I[tests[:, k]], I[~tests[:, k]]
        if not split:
            return leaf
        i, t, L, R = split
        a, z = grow(L, d - 1), grow(R, d - 1)
        if "at" not in a and "at" not in z and a["action"] == z["action"]:
            return leaf
        return dict(at=i, cut=t, left=a, right=z, prior=leaf)

    return grow(np.arange(len(data)), depth)


def act(model, u):
    while "at" in model:
        model = model["left" if u[model["at"]] <= model["cut"] else "right"]
    return model["action"]


def validate(model, rows):
    ds = []
    picks = Counter()
    for idx, x, y in rows:
        a = act(model, x)
        picks[a] += 1
        ds.append(y[0] - y[a])
    return dict(picks=[picks[i] for i in range(5)], result=count(np.array(ds)))


def dataset(root):
    for stage, log in enumerate(read(HERE / "index.json")):
        with gzip.open(root / f"wave{stage}.gz") as f:
            rows = json.load(f)
        assert digest(rows) == log["digest"]
        # First fit initializes the stream. All subsequent rows use the previous champion.
        j = 0 if stage else log["order"][0]
        yield log, [(z["id"], *z["rows"][j]) for z in rows]


def update(stream):
    models = []
    history = []
    for log, rows in stream:
        prev = models[-1]["trees"] if models else {}
        tests = {k: validate(m, rows) for k, m in prev.items()}
        history += rows
        trees = {
            name: train(history, d, actions)
            for name, d, actions in [
                ("fixed", 0, range(5)),
                ("simple", 1, range(5)),
                ("router", 3, range(5)),
                ("deny", 3, (0, 1, 4)),
            ]
        }
        step = dict(gene=log["champion"], n=len(history), tests=tests, trees=trees)
        print("LEARN50", step["n"], tests, flush=True)
        models.append(step)
    return models


if __name__ == "__main__":
    put(HERE / "models.json", update(dataset(Path(sys.argv[1]))))
