"""Two read channels over a persistent ledger. All post-checkpoint times are absolute."""

from .voices import *
from .. import reserve44, retest44
from ..recall44.world import signs, original, parallel
import gzip


def early(tape, bare):
    ar = v.Rich(tape)
    path = list(tape.start)
    tape.obj.reset()
    cfg = v.bank()[bare][-1]
    n = ar.size + ar.half
    pivot = n + (54 - n) // 2
    assert pivot <= 49
    while len(path) < 49:
        t = len(path) - ar.size
        if t in (0, ar.half):
            seen = {x for y, x in path}
            ar.action(
                0, path, t, [None if x in seen else x for x in tape.menu(path, t)]
            )
            features = ar.views[tuple(path[ar.size :])][-1]
            if t == 0:
                p = v.verdict(cfg, features, ())
            else:
                q = v.verdict(cfg, features, (p,))
                d = v.predict43(path)
                k = d["raw"] if d["enabled"] else 5 * q
        law = p if len(path) < n else k // 4 if len(path) < pivot else k % 4
        path.append(b.play_step(ar, path, path, law)[0])
    return tuple(path), n, k % 4, ar.fixed


def read_modes(tape, paid, n, law, fixed, r):
    present = paid[:n] + tuple(t for t, s in zip(paid[n:49], r) if s >= 0) + paid[49:]
    views = (paid, present)
    t = len(paid) - len(tape.start)
    seen = {x for y, x in paid}
    points = []
    replaced = []
    menus = {}
    cache = {}
    for m in range(4):
        source = views[m // 2]
        scorer = views[m % 2]
        if id(source) not in menus:
            menus[id(source)] = tuple(
                None if x in seen else x for x in tape.menu(source, t)
            )
        opts = menus[id(source)]
        signature = (opts, id(scorer) if law != 2 else 0)
        if signature not in cache:
            ar = v.Arena(tape)
            ar.fixed = fixed
            slot = ar.action(law, list(scorer), t, list(opts))
            cache[signature] = opts[slot]
        x = cache[signature]
        replaced.append(int(x is None))
        if x is None:
            x = tape.replace(paid, t)
        assert x not in seen
        points.append(x)
    return points, replaced


def buy(tape, x):
    loss, point = tape.obj.buy(list(x))
    assert tuple(point) == x and math.isfinite(loss)
    return float(loss), x


def static(r, law):
    return [
        law,
        len(r),
        min(r),
        max(r),
        sum(r),
        sum(z < 0 for z in r),
        r.index(min(r)),
        r[-1],
        len(set(r)),
        sum(a > b for a, b in zip(r, r[1:])),
    ]


def observations(r, phase, points, miss):
    d = [int(points[i] != points[j]) for i, j in itertools.combinations(range(4), 2)]
    return [
        min((0,) + phase),
        max((0,) + phase),
        sum(phase),
        sum(i < 0 for i in phase),
        phase[-1] if phase else 0,
        len(set(phase)),
        len(set(points)),
        *d,
        *miss,
    ]


def develop(tape, path, n, law, fixed, keep=False):
    r = signs(path[:49], n)
    tape.obj.reset()
    nodes = []
    leaves = []

    def walk(paid):
        if len(paid) == 54:
            leaves.append(v.view(paid))
            return -len(leaves)
        idx = len(nodes)
        nodes.append(None)
        prefix = signs(paid, 49)
        points, miss = read_modes(tape, paid, n, law, fixed, r)
        edges = {}
        for point in points:
            if point not in edges:
                edges[point] = walk(paid + (buy(tape, point),))
        nodes[idx] = [
            list(prefix),
            observations(r, prefix, points, miss),
            [edges[z] for z in points],
        ]
        return idx

    walk(path[:49])
    assert leaves[0] == v.view(path)
    calls = len(nodes) + len(leaves) - 1
    v.query_meter(tape.row, calls)
    row = dict(
        r=list(r),
        law=law,
        nodes=nodes,
        val=[v.diff(z, leaves[0]) for z in leaves],
        calls=calls,
    )
    return (row, leaves) if keep else row


def episodes(panel, tag, batch):
    f = v.policies()[0]
    for off in (0, 1):
        for flip in range(1 + (tag != "bbob")):
            key = f"{batch}_{off}_{flip}"
            for i, task, s in panel.fresh(tag, batch, bool(off), bool(flip)):
                prior = v.play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    for bare, model in enumerate((v.fixed(), v.BASELINE)):
                        a = v.base(f, prior, trip, model)[1]
                        v.query_meter(trip[0], len(a))
                        yield [tag, key, i, j, bare], v.Tape(trip[0], a, s + 800 + j)


def replay(job):
    tag, batch, folder = job
    doc = read(b.HERE / f"{tag}{batch}.json")
    samples = []
    for idx, tape in episodes(reserve44, tag, batch):
        t, key, i, j, bare = idx
        rec = doc[key][4 * i + j][("main", "bare")[bare]]
        path, n, d, fixed = original(tape, bare)
        assert signs(path[:49], n) == tuple(rec["rank"])
        if min(rec["rank"]) >= 0:
            continue
        info = develop(tape, path, n, d["plan"] % 4, fixed)
        samples.append(dict(idx=idx, **info))
    with gzip.open(
        folder / f"{tag}{batch}.gz", "wt", encoding="utf8", compresslevel=2
    ) as fp:
        json.dump(samples, fp, separators=(",", ":"))
    out = dict(
        t=tag,
        b=batch,
        n=len(samples),
        states=sum(len(r["nodes"]) for r in samples),
        calls=sum(r["calls"] for r in samples),
        sha=digest(samples),
    )
    print("WORLD45", tag, batch, out["sha"], out["n"], out["calls"], flush=True)
    return out


def assemble(folder, only=None):
    assert b.seal() == read(b.HERE / "seal.json")
    assert retest44.run() == read(SRC / "retest44.json")
    folder.mkdir(exist_ok=True, parents=True)
    records = parallel(
        replay,
        [
            (t, k, folder)
            for t in retest44.TAGS
            if not only or only == t
            for k in (0, 1)
        ],
    )
    if only:
        assert all(r in read(HERE / "meter.json") for r in records)
    else:
        put(HERE / "meter.json", records)


if __name__ == "__main__":
    assemble(Path(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else None)
