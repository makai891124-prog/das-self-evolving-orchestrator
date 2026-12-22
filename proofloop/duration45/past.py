"""Build outcome-free, candidate-specific features from the paid history only."""

from ..restore45.blind import *
from .. import review45 as audit
from time import perf_counter

ROOT = Path(__file__).parent


def geometry(paid, points):
    # Scale by distances from the incumbent. Quantize comparisons before model fitting.
    y = np.array([y for y, x in paid])
    X = np.asarray([x for y, x in paid], float)
    j = np.argmin(y)
    D = X - X[j]
    Z = np.asarray(points, float) - X[j]
    scale = max(1e-12, np.mean(np.sum(D * D, axis=1)))
    G = D @ D.T / scale
    C = Z @ D.T / scale
    R = np.sum(Z * Z, axis=1) / scale
    dist = np.maximum(0, R[:, None] - 2 * C + np.diag(G))
    rank = np.mean(y[:, None] > y + 1e-9, axis=1)
    target = (y - y[j]) / max(y.max() - y[j], 1e-12)
    # Paired approximate local and global linear fits. Use no simulator queries.
    cols = [R, np.mean(Z != 0, axis=1), np.sum((Z != 0), axis=1), dist.min(axis=1)]
    for h in (0.03, 1.0):
        W = np.linalg.solve(G + h * np.eye(len(y)), C.T).T
        cols.extend(
            [W @ target, W @ rank, R - np.sum(W * C, axis=1), np.sum(abs(W), axis=1)]
        )
    closest = np.argsort(np.round(dist, 10), kind="stable")
    for n in (1, 4, 12):
        ids = closest[:, :n]
        cols.extend(
            [
                np.mean(v[ids], axis=1)
                for v in (target, rank, np.arange(len(y)) / len(y))
            ]
        )
    return np.rint(
        np.clip(np.round(np.stack(cols, axis=1) * 100, 7), -5000, 5000)
    ).astype(int)


def choices(tape, paid, n, law, fixed, r):
    t = len(paid) - 49
    points, miss = read_modes(tape, paid, n, law, fixed, r)
    p = signs(paid, 49)
    base = features(r, law, p, observations(r, p, points, miss))
    geo = geometry(paid, points)
    pool = []
    for m in range(1, 4):
        if points[m] in points[:1]:
            continue
        x = base + geo[0].tolist() + geo[m].tolist() + (geo[m] - geo[0]).tolist()
        for stop in range(t + 1, 6):
            s = [0] * t + [m] * (stop - t) + [0] * (5 - stop)
            pool.append([code(s), [m, t, stop, stop - t] + x])
    return points, pool


def harvest(job):
    tag, batch, folder = job
    doc = read(HERE / f"{tag}{batch}.json")
    result = []
    for idx, tape in episodes(panel, tag, batch):
        t, key, i, j, bare = idx
        path, n, d, f = original(tape, bare)
        r = signs(path[:49], n)
        rec = doc[key][4 * i + j][("main", "bare")[bare]]
        assert rec["r"] == list(r)
        if min(r) >= 0:
            continue
        pool = []
        for h in range(49, 54):
            pts, options = choices(tape, path[:h], n, d["plan"] % 4, f, r)
            assert pts[0] == path[h][1]
            pool.extend(options)
        result.append([idx, pool])
    with gzip.open(
        folder / f"{tag}{batch}.gz", "wt", encoding="utf8", compresslevel=1
    ) as fp:
        json.dump(result, fp, separators=(",", ":"))
    print("PAST45", tag, batch, len(result), digest(result), flush=True)
    return [tag, batch, len(result), digest(result)]


def assemble(folder, only=None):
    assert audit.run() == read(SRC / "review45.json")
    folder.mkdir(parents=True, exist_ok=True)
    logs = parallel(
        harvest,
        [
            (t, k, folder)
            for t in panel.SIZES
            if only is None or t == only
            for k in range(2)
        ],
    )
    if only:
        assert all(row in read(ROOT / "meter.json") for row in logs)
    else:
        put(ROOT / "meter.json", logs)


if __name__ == "__main__":
    assemble(Path(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else None)
