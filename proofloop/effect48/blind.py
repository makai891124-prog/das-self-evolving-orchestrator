"""Only the physical prefix and frozen weights are visible to the controller."""

from .challenge import *
from .. import panels48 as panel


@lru_cache(None)
def trained():
    log = read(HERE / "weights.json")
    test = read(HERE / "challenge.json")
    return log, test


def heads(s):
    return {k: probability(z["model"], s) for k, z in trained()[0][-1]["heads"].items()}


def preempt(state):
    x = state[-1]
    return bool(x and x[17] and x[30] > 26)


def primary(tape, route):
    state = base.start(tape, route)
    if preempt(state):
        path = state[0]
        for _ in range(5):
            path += (buy(tape, base.move(tape, path, state, 1)),)
        v.query_meter(tape.row, 54 - len(tape.start))
        assert len(set(z for _, z in path)) == len(path) == 54
        return state, path, [], 3
    _, path, pts, sig = prepare(tape, route, state)
    s = expand(sig) if sig else []
    action = predict(trained()[1]["model"], s)
    return state, finish(tape, state, path, pts, action), s, action


def replay(s, early):
    log, test = trained()
    obj = log[-1]
    ids = dict(
        real=predict(test["model"], s),
        fixed=predict(test["guard"], s),
        clone=choose(test["clone"], s) if s else 0,
        rival=choose(test["rival"], s) if s else 0,
        direct=predict(obj["models"]["direct"], s),
        first=0,
        late=1,
        both=2,
        previous=int(bool(s and s[295] * s[307] > 7)),
        reverse=int(not predict(test["model"], s)),
    )
    ids.update({k: predict(obj["models"][v], s) for k, v in obj["views"].items()})
    for j, o in enumerate(log):
        ids[f"wave{j}"] = predict(o["models"].get(o["winner"], {}), s)
        ids[f"keep{j}"] = choose(test["archive"][j]["leader"], s) if s else 0
    p = heads(s) if s else {}
    ids.update(
        joint=int(bool(s and p["gain"] > p["loss"])),
        old_bit=int(bool(s and s[293] <= -5)),
    )
    if not s:
        ids = dict.fromkeys(ids, 3 if early else 0)
    ids["read"] = 0
    return ids


def probe(tape, route):
    state, path, s, action = primary(tape, route)
    y = v.view(path)
    pay, n, law, f, r, pts, x = state
    early = preempt(state)
    # Evaluate full visibility only after the actual policy has committed.
    orig = base.last.prior.original(tape, route)[0]
    assert orig[:49] == pay
    ref = v.view(orig)
    calls = 0
    stages = [ref] * 6
    ends = [ref] * 3
    if s:
        points, _ = read_modes(tape, orig[:52], n, law, f, r)
        assert orig[:52] == path[:52] and points[0] != points[1]
        stages, ends, calls = audit(tape, state, orig[:52], points[:2])
        assert ends[0] == ref
    ends = ends + [y if early else ref]
    ids = replay(s, early)
    assert ids["real"] == action and y == ends[action]
    ar = v.Rich(tape)
    out = dict(
        rank=ar.run(0, 0)[0],
        predict=ar.run(3, 3)[0],
        single=ar.run(0, lambda z, _: v.base42(z))[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=v.retry(tape.row, tape.start, tape.seed),
    )
    out.update({k: ends[i] for k, i in ids.items()})
    return y, dict(
        reached=bool(s),
        s=s,
        early=early,
        eligible=bool(x),
        calls=calls,
        prefix=len(tape.start),
        rel=compare(stages),
        pair=compare(ends),
        id=ids,
        delta={k: v.diff(y, z) for k, z in out.items()},
        relative={k: v.diff(z, ref) for k, z in out.items()},
    )


def seal():
    assert old.seal() == read(old.ROOT / "seal.json") and B.run() == read(
        SRC / "retest47.json"
    )
    files = list(HERE.glob("*.py")) + [HERE / "plan.md", old.ROOT / "seal.json"]
    files += [
        SRC / name
        for name in (
            "panels48.py",
            "panels48.md",
            "cost48.py",
            "identify48.py",
            "identify48.json",
            "calibration48.py",
            "retest47.json",
        )
    ]
    files += [
        HERE / (s + ".json")
        for s in (
            "advice",
            "sources",
            "proposals",
            "index",
            "weights",
            "challenge",
            "assets",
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
        print("EFFECT48", tag, k, digest(z), flush=True)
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
