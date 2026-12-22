"""Do not construct the replay tree or read an unchosen outcome during deployment."""

from .induce import *
from .. import reserve45 as fresh
from ..restore45 import blind as first


@lru_cache(None)
def heads():
    return (
        read(ROOT / "heads.json"),
        read(ROOT / "target.json"),
        read(ROOT / "trade.json")["selected"],
    )


def score(opts, variant):
    h, r, o = heads()
    if variant == "unrestricted":
        variant = "joint"
        o = read(ROOT / "trade.json")["frontier"][0]
    scores = []
    for c, x in opts:
        model = h["models"]["small" if variant == "small" else "full"]
        z = predict(model, x)
        if variant == "rare":
            z = predict(r["model"], x)
        elif variant == "joint":
            z += o["weight"] * predict(r["model"], x)
        scores.append((c, z))
    th = {"joint": o["theta"], "rare": r["threshold"], "zero": 0, **h["thresholds"]}[
        variant
    ]
    return select(scores, th)


def live_interval(tape, bare):
    paid, n, law, f = early(tape, bare)
    r = signs(paid, n)
    c = 0
    for t in range(5):
        if not c and min(r) < 0:
            points, opts = choices(tape, paid, n, law, f, r)
            c = score(opts, "joint")
        else:
            points = read_modes(tape, paid, n, law, f, r)[0]
        paid += (buy(tape, points[SCHEDULES[c][t]]),)
    assert len(set(x for y, x in paid)) == len(paid) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return paid, c


def test(tape, bare):
    actual, c = live_interval(tape, bare)
    y = v.view(actual)
    previous = first.live(tape, bare)
    path, n, d, f = original(tape, bare)
    r = signs(path[:49], n)
    law = d["plan"] % 4
    assert path[:49] == actual[:49] == previous[0][:49]
    base = v.view(path)
    control = v.Rich(tape)
    results = dict(
        old=base,
        v44b=v.view(b.deploy(tape, bare)[0]),
        single=control.run(0, lambda z, _: v.base42(z))[0],
        predict=control.run(3, 3)[0],
        rank=control.run(0, 0)[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=v.retry(tape.row, tape.start, tape.seed),
    )
    styles = ("joint", "rare", "small", "seek", "full", "zero", "unrestricted")
    if min(r) < 0:
        pool = []
        for t in range(5):
            pts, opts = choices(tape, path[: 49 + t], n, law, f, r)
            assert pts[0] == path[49 + t][1]
            pool.extend(opts)
        codes = {k: score(pool, k) for k in styles}
        codes.update(
            early=pool[0][0] if pool else 0,
            global_best=68,
            fixed_anchor=512,
            random=random.Random(tape.seed + 4591).choice(pool)[0] if pool else 0,
        )
        graph, ends = develop(tape, path, n, law, f, True)
        labels = expanded(graph)
        ceiling = any(labels[i] > 0 for i, x in pool)
        calls = graph["calls"]
    else:
        codes = dict.fromkeys(
            [*styles, "early", "global_best", "fixed_anchor", "random"], 0
        )
        ceiling = False
        labels = [0] * 1024
        ends = [base]
        calls = 0
    codes["prior"] = code(previous[-1])
    for k in ("joint", "rare", "full", "seek"):
        codes[k + "_hold"] = code(closure(SCHEDULES[codes[k]]))
    assert codes["joint"] == c
    ids = {k: leaf(graph, SCHEDULES[i]) if calls else 0 for k, i in codes.items()}
    results.update({k: ends[j] for k, j in ids.items()})
    assert (
        results["joint"] == y
        and results["prior"] == v.view(previous[0])
        and (actual == path) == (ids["joint"] == 0)
    )
    return y, dict(
        n=n,
        prefix=len(tape.start),
        r=list(r),
        law=law,
        calls=calls,
        paths=len(ends),
        win=packed(labels, 1),
        loss=packed(labels, -1),
        interval=int(ceiling),
        codes=codes,
        leaf=ids,
        delta={k: v.diff(y, z) for k, z in results.items()},
        relative={k: v.diff(z, base) for k, z in results.items()},
    )


def seal():
    assert first.seal() == read(HERE / "seal.json")
    assert audit.run() == read(SRC / "review45.json")
    files = list(ROOT.glob("*.py")) + [
        ROOT / "plan.md",
        HERE / "seal.json",
        SRC / "reserve45.py",
        SRC / "reserve45.md",
        SRC / "review45.json",
    ]
    files += [
        ROOT / (k + ".json")
        for k in ("observations", "meter", "heads", "target", "trade")
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, batch):
    assert seal() == read(ROOT / "seal.json")
    table = {}
    for (t, key, i, j, bare), tape in episodes(fresh, tag, batch):
        if not bare:
            main, x = test(tape, 0)
        else:
            cut, y = test(tape, 0)
            legacy, z = test(tape, 1)
            table.setdefault(key, []).append(
                dict(
                    i=i,
                    j=j,
                    main=x,
                    cut=y,
                    bare=z,
                    front=v.diff(main, cut),
                    router=v.diff(cut, legacy),
                )
            )
    for k, z in table.items():
        print("TEST45", tag, k, digest(z), flush=True)
    target = ROOT / f"{tag}{batch}.json"
    if target.exists():
        assert read(target) == table
    else:
        target.write_bytes(
            (json.dumps(table, separators=(",", ":"), sort_keys=True) + "\n").encode()
        )


def execute(job):
    run(*job)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        parallel(execute, [(t, i) for t in fresh.SIZES for i in range(2)])
    elif sys.argv[1] == "seal":
        put(ROOT / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
