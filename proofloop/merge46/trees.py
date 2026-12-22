"""Finite experiments on selective access. Each physical prefix is evaluated only once."""

from .council import *
import gzip


def shape(pts):
    return tuple(pts.index(p) for p in pts)


def local(paid, points):
    # Distances, directional agreement and rank support under changes of units.
    y = np.array([i for i, _ in paid])
    x = np.asarray([p for _, p in paid], dtype=float)
    z = np.asarray(points, dtype=float)
    x0 = x[np.argmin(y)]
    X = x - x0
    Z = z - x0
    ranks = (y[:, None] > y + 1e-9).sum(axis=1)
    a = np.sum(X * X, axis=1)
    b = np.sum(Z * Z, axis=1)
    overlap = Z @ X.T
    dist = b[:, None] + a - 2 * overlap
    order = np.argsort(np.round(dist, 8), axis=1, kind="stable")
    close = order[:, :5]
    ids = np.arange(len(y))
    # Project only on the direction of the proposed step. A difference of many
    # coordinates can otherwise look indistinguishable from a small perturbation.
    dot = np.round(overlap, 8)
    corr = dot @ (ranks - ranks.mean())
    out = [
        np.sum(Z != 0, axis=1),
        np.sum(dist <= b[:, None] + 1e-9, axis=1),
        ranks[order[:, 0]],
        ranks[close].sum(axis=1),
        np.max(ids[close], axis=1),
        np.min(np.where(dot > 1e-9, ranks, 99), axis=1),
        np.sum(dot > 1e-9, axis=1),
        np.sum(dot < -1e-9, axis=1),
        np.rint(
            np.clip(np.round(corr / (1e-8 + np.sum(abs(dot), axis=1)), 6), -99, 99)
        ),
    ]
    return np.stack(out, axis=1).astype(int)


def sense(paid, points, miss):
    p = prior.signs(paid, 49)
    # Retain the four views even when multiple masks are physically identical.
    g = local(paid, points) if len(set(points)) > 1 else np.zeros((4, 9), dtype=int)
    return [list(p), list(shape(points)), list(miss), g.ravel().tolist()]


def explore(tape, path, n, law, f):
    r = signs(path[:49], n)
    tape.obj.reset()
    nodes = []
    ends = []

    def walk(paid):
        if len(paid) == 54:
            ends.append(v.view(paid))
            return -len(ends)
        j = len(nodes)
        nodes.append(None)
        points, miss = read_modes(tape, paid, n, law, f, r)
        fields = sense(paid, points, miss)
        nxt = {}
        for x in points:
            if x not in nxt:
                nxt[x] = walk(paid + (buy(tape, x),))
        nodes[j] = [fields, [nxt[x] for x in points]]
        return j

    walk(path[:49])
    assert ends[0] == v.view(path)
    calls = len(nodes) + len(ends) - 1
    v.query_meter(tape.row, calls)
    return (
        dict(
            r=list(r),
            law=law,
            nodes=nodes,
            val=[v.diff(y, ends[0]) for y in ends],
            calls=calls,
        ),
        ends,
    )


def signs_table(row):
    def walk(j):
        if j < 0:
            return [row["val"][-1 - j]]
        return [z for k in row["nodes"][j][1] for z in walk(k)]

    return walk(0)


def harvest(job):
    stage, t, batch, folder = job
    sheet = read((prior.ROOT if stage else prior.HERE) / f"{t}{batch}.json")
    rows = []
    for (tag, key, i, j, bare), tape in episodes(
        reserve45 if stage else panels45, t, batch
    ):
        arms = (
            [("main", 0)]
            if not bare
            else ([("cut", 0), ("bare", 1)] if stage else [("bare", 1)])
        )
        for arm, route in arms:
            rec = sheet[key][4 * i + j][arm]
            if min(rec["r"]) >= 0:
                continue
            path, n, d, f = prior.original(tape, route)
            row, ends = explore(tape, path, n, d["plan"] % 4, f)
            assert (
                row["r"] == rec["r"]
                and row["law"] == rec["law"]
                and row["calls"] == rec["calls"]
            )
            vals = signs_table(row)
            assert all(
                int(prior.packed(vals, s), 16) == int(rec[k], 16)
                for k, s in (("win", 1), ("loss", -1))
            )
            rows.append(dict(id=[stage, t, key, i, j, arm], **row))
    name = f"s{stage}_{t}{batch}"
    with gzip.open(
        folder / (name + ".gz"), "wt", encoding="utf8", compresslevel=2
    ) as fp:
        json.dump(rows, fp, separators=(",", ":"))
    data = dict(
        name=name,
        n=len(rows),
        states=sum(len(r["nodes"]) for r in rows),
        calls=sum(r["calls"] for r in rows),
        sha=digest(rows),
    )
    print("TREE46", name, data["n"], data["states"], data["sha"], flush=True)
    return data


def compile_rows(folder, tag=None):
    assert audit.run() == read(SRC / "review45.json") and later.run() == read(
        SRC / "retest45.json"
    )
    folder.mkdir(exist_ok=True, parents=True)
    result = parallel(
        harvest,
        [
            (stage, t, batch, folder)
            for stage in range(2)
            for t in audit.SIZES
            if not tag or tag == t
            for batch in range(2)
        ],
    )
    if tag:
        assert all(x in read(HERE / "index.json") for x in result)
        return
    put(HERE / "index.json", result)
    for stage in range(2):
        rows = []
        for z in result:
            if not z["name"].startswith(f"s{stage}_"):
                continue
            with gzip.open(folder / (z["name"] + ".gz"), "rt", encoding="utf8") as fp:
                part = json.load(fp)
            assert digest(part) == z["sha"]
            rows.extend(part)
        path = HERE / f"data{stage}.json"
        if not path.exists():
            path.write_bytes(
                (
                    json.dumps(rows, sort_keys=True, separators=(",", ":")) + "\n"
                ).encode()
            )
        assert read(path) == rows


if __name__ == "__main__":
    compile_rows(Path(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else None)
