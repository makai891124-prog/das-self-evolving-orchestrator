"""Grow an online router for within-block benefit. Train only on settled rows."""

from .world import *
from collections import Counter, defaultdict
import itertools


def flatten(table):
    # Contiguous groups of four for every prior, start, encoding and arm.
    return [r[a] for k, group in sorted(table.items()) for a in ARMS for r in group]


def archive(path):
    index = read(HOME / "index.json")
    for phase in range(4):
        rows = []
        for z in index:
            if int(z["name"][0]) != phase // 2 or int(z["name"][-1]) != phase % 2:
                continue
            with gzip.open(path / (z["name"] + ".gz")) as data:
                table = json.load(data)
            assert digest(table) == z["digest"]
            rows += flatten(table)
        yield rows


def decision(t, x):
    while isinstance(t, list):
        k, threshold, left, right = t
        t = left if x[k] <= threshold else right
    return t


def pick(model, row):
    i = decision(model["early"], row["root"])
    return i * N + decision(model["late"][i], row["late"][i])


def gain(values):
    return np.sign(values[:, :1] - values)


def centered(values):
    return 4 * values - np.repeat(
        values.reshape(-1, 4, values.shape[1]).sum(axis=1), 4, axis=0
    )


def arrays(rows):
    for i in range(0, len(rows), 4):
        group = [z["id"] for z in rows[i : i + 4]]
        assert [z[4] for z in group] == list(range(4))
        assert all(z[:4] == group[0][:4] and z[5] == group[0][5] for z in group)
    Y = np.array([z["y"] for z in rows])
    X = np.array([z["root"] for z in rows])
    L = np.array([z["late"] for z in rows])
    D = np.array([z["id"][1] for z in rows])
    assert X.shape[1] == 39 + len(signals()) and L.shape[2] == 50 + len(signals())
    return X, L, Y, D


def tree(X, M, depth, features):
    # Every node can decline the split. All dot products are small integers.
    def grow(ix, d):
        sums = M[ix].sum(axis=0)
        best = int(sums.argmax())
        if not d or len(ix) < 48:
            return best
        current = sums[best]
        split = None
        for k in features:
            x = X[ix, k]
            ts = np.unique(x)
            if len(ts) > 12:
                ts = np.unique(np.quantile(x, np.arange(1, 10) / 10, method="lower"))
            gate = x[:, None] <= ts
            n = gate.sum(axis=0)
            left = gate.T.astype(float) @ M[ix].astype(float)
            rank = left.max(1) + (sums - left).max(1)
            rank[np.minimum(n, len(ix) - n) < 20] = -1e10
            j = int(rank.argmax())
            if rank[j] > current:
                current = rank[j]
                split = k, int(ts[j]), gate[:, j]
        if split is None:
            return best
        k, t, mask = split
        a = grow(ix[mask], d - 1)
        z = grow(ix[~mask], d - 1)
        return a if a == z else [k, t, a, z]

    return grow(np.arange(len(X)), depth)


def fit(data, depth, credit, late_info=True, council=True):
    X, L, Y, D = data
    q = gain(Y)
    # Mix gain with its within-prior residual. Theory-neutral controls below.
    utility = 4 * q + credit * centered(q)
    fe = [j for j in range(X.shape[1]) if council or j < 39]
    fl = [j for j in range(L.shape[2]) if council or not 45 <= j < 45 + len(signals())]
    options = []
    values = []
    for i in range(A):
        x = L[:, i]
        t = tree(x, utility[:, i * N : (i + 1) * N], depth if late_info else 0, fl)
        options.append(t)
        j = [i * N + decision(t, row) for row in x]
        values.append(q[np.arange(len(X)), j])
    V = np.array(values).T
    early = tree(X, 4 * V + credit * centered(V), depth, fe)
    return dict(early=early, late=options)


def policies(rows):
    data = arrays(rows)
    group = {}
    for depth in (1, 2):
        for weight in (0, 1, 4):
            group[f"d{depth}w{weight}"] = fit(data, depth, weight)
    group["no_current"] = fit(data, 2, 1, False)
    group["no_model"] = fit(data, 2, 1, True, False)
    group["hold"] = dict(early=0, late=group["d2w1"]["late"])
    group["fixed"] = fit(data, 0, 0)
    return group


def grade(t, rows):
    ids = np.asarray([pick(t, z) for z in rows])
    Y = np.array([z["y"] for z in rows])
    g = gain(Y)
    net = g[np.arange(len(Y)), ids]
    timing = centered(g)[np.arange(len(Y)), ids]
    ds = defaultdict(int)
    for z, n in zip(rows, net):
        ds[z["id"][1]] += int(n)
    return dict(
        n=len(Y),
        net=int(net.sum()),
        timing4=int(timing.sum()),
        drops=dict(ds),
        loss=int((net < 0).sum()),
        routes=np.bincount(ids, minlength=21).tolist(),
    )


def select(past, names):
    result = {}
    for name in names:
        ds = Counter()
        grades = [step[name] for step in past]
        for z in grades:
            ds.update(z["drops"])
        net = sum(z["net"] for z in grades)
        robust = net - sum(max(v, 0) for _, v in ds.most_common(2))
        lift = sum(z["timing4"] for z in grades)
        result[name] = [min(robust * 4, lift), lift, robust, net]
    return max(result, key=result.get), result


def collisions(rows, model):
    # Find minimal consistent swaps for a gate that prescribes an incorrect action.
    best = {}
    for z in rows:
        j = pick(model, z)
        y = z["y"]
        delta = y[0] - y[j]
        if not delta:
            continue
        key = (z["id"][1], j)
        best.setdefault(key, {}).setdefault(int(delta > 0), z["id"])
    shared = [[t, j, k[0], k[1]] for (t, j), k in best.items() if len(k) == 2]
    return dict(count=len(shared), examples=shared[:4])


def train(path):
    rows = []
    log = []
    past = []
    for i, new in enumerate(archive(path)):
        if i:
            checks = {k: grade(m, new) for k, m in log[-1]["models"].items()}
            past.append(checks)
        else:
            checks = {}
        rows += new
        models = policies(rows)
        name, score = select(past, [k for k in models if k.startswith("d")])
        elem = dict(
            models=models,
            selected=name,
            objective=score,
            prior=checks,
            n=len(rows),
            attacks=collisions(rows, models[name]),
        )
        log.append(elem)
        print(
            "LEARN51",
            i,
            len(rows),
            name,
            score[name],
            elem["attacks"]["count"],
            models[name],
            flush=True,
        )
    put(HOME / "models.json", log)


if __name__ == "__main__":
    train(Path(sys.argv[1]))
