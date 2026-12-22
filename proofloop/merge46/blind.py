"""Frozen all-prefix policy. Only the primary is run before any reference branch."""

from .reuse import *
from .. import panels46 as panel


@lru_cache(None)
def policies():
    obj = read(HERE / "transfer.json")
    w = read(HERE / "rules.json")
    models = {
        "shared": obj["model"],
        "without_model": obj["without_model"],
        **w["models"],
    }
    models.update(
        {f"stage{i}": z["cases"]["full"]["model"] for i, z in enumerate(w["history"])}
    )
    models.update({f"pool{i}": z["model"] for i, z in enumerate(obj["log"])})
    models.update(
        {
            f"drop{i}": expand(obj["program"][:i] + obj["program"][i + 1 :])
            for i in range(len(obj["program"]))
        }
    )
    models["no_council"] = [x for x in models["shared"] if x[1] < 90]
    models["no_geometry"] = [x for x in models["shared"] if x[1] < 27 or x[1] >= 90]
    return models


def follow(row, seq):
    i = 0
    for m in seq:
        i = row["nodes"][i][1][m]
    return -1 - i


def probe(tape, route):
    models = policies()
    path, sequence = live(tape, route, models["shared"])
    y = v.view(path)
    original, n, d, f = prior.original(tape, route)
    assert original[:49] == path[:49]
    r = signs(original[:49], n)
    law = d["plan"] % 4
    base = v.view(original)
    control = v.Rich(tape)
    out = dict(
        old=base,
        rank=control.run(0, 0)[0],
        predict=control.run(3, 3)[0],
        single=control.run(0, lambda z, _: v.base42(z))[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=v.retry(tape.row, tape.start, tape.seed),
    )
    old45, _, _, seq = prior.first.live(tape, route)
    oldb, interval = prior.live_interval(tape, route)
    fixed = dict(
        v45=code(seq),
        v45b=interval,
        one=256,
        two=512,
        three=768,
        uniform=68,
        random=random.Random(tape.seed + 46001).randrange(1024),
        first=sequence[0] * 256,
        late=code([0] + sequence[1:]),
    )
    if min(r) < 0:
        row, ends = explore(tape, original, n, law, f)
        values = signs_table(row)
        codes = {k: code(replay(row, m)[0]) for k, m in models.items()}
        codes.update(fixed)
        ids = {k: follow(row, SCHEDULES[c]) for k, c in codes.items()}
        calls = row["calls"]
        root = fields(r, law, row["nodes"][0][0])
    else:
        values = [0] * 1024
        codes = dict.fromkeys([*models, *fixed], 0)
        ids = codes.copy()
        ends = [base]
        calls = 0
        root = []
    out.update({k: ends[i] for k, i in ids.items()})
    assert codes["shared"] == code(sequence) and out["shared"] == y
    assert out["v45"] == v.view(old45) and out["v45b"] == v.view(oldb)
    assert (path == original) == (ids["shared"] == 0)
    return y, dict(
        n=n,
        prefix=len(tape.start),
        r=list(r),
        law=law,
        calls=calls,
        paths=len(ends),
        root=root,
        win=prior.packed(values, 1),
        loss=prior.packed(values, -1),
        codes=codes,
        leaf=ids,
        delta={k: v.diff(y, z) for k, z in out.items()},
        relative={k: v.diff(z, base) for k, z in out.items()},
    )


def seal():
    assert prior.seal() == read(prior.ROOT / "seal.json")
    assert later.run() == read(SRC / "retest45.json")
    files = list(HERE.glob("*.py")) + [
        HERE / "plan.md",
        prior.ROOT / "seal.json",
        SRC / "panels46.py",
        SRC / "panels46.md",
        SRC / "retest45.json",
        SRC / "partition46.json",
    ]
    files += [
        HERE / (s + ".json")
        for s in (
            "advice",
            "sources",
            "proposals",
            "data0",
            "data1",
            "index",
            "rules",
            "transfer",
        )
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, batch):
    assert seal() == read(HERE / "seal.json")
    table = {}
    for (t, key, i, j, bare), tape in episodes(panel, tag, batch):
        if not bare:
            full, x = probe(tape, 0)
        else:
            cut, y = probe(tape, 0)
            legacy, z = probe(tape, 1)
            table.setdefault(key, []).append(
                dict(
                    i=i,
                    j=j,
                    main=x,
                    cut=y,
                    bare=z,
                    front=v.diff(full, cut),
                    router=v.diff(cut, legacy),
                )
            )
    for k, z in table.items():
        print("CHECK46", tag, k, digest(z), flush=True)
    p = HERE / f"{tag}{batch}.json"
    if p.exists():
        assert read(p) == table
    else:
        p.write_bytes(
            (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


def execute_job(job):
    run(*job)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        parallel(execute_job, [(t, i) for t in panel.SIZES for i in range(2)])
    elif sys.argv[1] == "seal":
        put(HERE / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
