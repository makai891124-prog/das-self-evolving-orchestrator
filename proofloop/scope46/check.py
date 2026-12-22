"""Live two-way routing. Reference paths and labels are evaluated after commitment."""

from .distill import *
from .. import reserve46 as panel


@lru_cache(None)
def options():
    d = read(STORE / "distinctions.json")
    return {
        **d["models"],
        **{f"turn{i}": r["model"] for i, r in enumerate(d["history"])},
    }


def choose(r, x):
    menu = options()
    picks = {k: select(m, r, x) for k, m in menu.items()}
    # Mechanical negative controls for the fitted binary gate.
    assert menu["net"]["key"] == ["bit", 39, 16]
    assert picks["net"] == ("at0m1" if x[39] > 16 else "at3m1")
    picks["reverse"] = "at3m1" if x[39] > 16 else "at0m1"
    picks["different"] = "at0m1" if x[17] else "at3m1"
    picks["views"] = "at0m1" if x[16] > 1 else "at3m1"
    picks["original"] = "at0m1" if x[30] > 16 else "at3m1"
    return picks


def primary(tape, route):
    path, n, law, f = early(tape, route)
    r = signs(path, n)
    selected = "read"
    x = []
    for t in range(5):
        points, miss = read_modes(tape, path, n, law, f, r)
        if t == 0 and min(r) < 0:
            x = fields(r, law, sense(path, points, miss))
            selected = select(options()["net"], r, x)
        path += (buy(tape, points[SCHEDULES[MENU[selected]][t]]),)
    v.query_meter(tape.row, 54 - len(tape.start))
    assert len(set(z for y, z in path)) == len(path) == 54
    return path, x, selected


def test(tape, route):
    path, x, pick = primary(tape, route)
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
    other, interval = prior.live_interval(tape, route)
    if x:
        row, ends = explore(tape, original, n, law, f)
        values = signs_table(row)
        calls = row["calls"]
        assert x == fields(r, law, row["nodes"][0][0])
        selections = choose(r, x)
        assert selections["net"] == pick
        codes = {**MENU, "v45b": interval}
        models = first.policies()
        for k in EXPERTS:
            if k not in MENU:
                codes[k] = code(replay(row, models[k])[0])
        codes.update({"policy_" + k: codes[name] for k, name in selections.items()})
        ids = {s: first.follow(row, SCHEDULES[c]) for s, c in codes.items()}
    else:
        selections = {
            k: "read" for k in (*options(), "reverse", "different", "views", "original")
        }
        codes = dict.fromkeys(
            [*EXPERTS, "v45b", *["policy_" + k for k in selections]], 0
        )
        ids = codes.copy()
        values = [0] * 1024
        calls = 0
        ends = [base]
    out.update({k: ends[j] for k, j in ids.items()})
    assert (
        out["policy_net"] == y
        and (path == original) == (ids["policy_net"] == 0)
        and out["v45b"] == v.view(other)
    )
    return y, dict(
        n=n,
        prefix=len(tape.start),
        r=list(r),
        law=law,
        calls=calls,
        paths=len(ends),
        root=x,
        win=prior.packed(values, 1),
        loss=prior.packed(values, -1),
        codes=codes,
        leaf=ids,
        choices=selections,
        delta={k: v.diff(y, z) for k, z in out.items()},
        relative={k: v.diff(z, base) for k, z in out.items()},
    )


def seal():
    assert first.seal() == read(HERE / "seal.json") and report.run() == read(
        SRC / "review46.json"
    )
    files = list(STORE.glob("*.py")) + [
        STORE / "plan.md",
        STORE / "distinctions.json",
        HERE / "seal.json",
        SRC / "reserve46.py",
        SRC / "reserve46.md",
        SRC / "review46.json",
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, batch):
    assert seal() == read(STORE / "seal.json")
    table = {}
    for (t, k, i, j, bare), tape in episodes(panel, tag, batch):
        if not bare:
            full, x = test(tape, 0)
        else:
            cut, y = test(tape, 0)
            legacy, z = test(tape, 1)
            table.setdefault(k, []).append(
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
        print("SECOND46", tag, k, digest(z), flush=True)
    p = STORE / f"{tag}{batch}.json"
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
        put(STORE / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
