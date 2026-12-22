"""Prospective follow-up. Only resolve action availability at the historical pivot."""

from .discover import *
from .. import reserve44 as panel


@lru_cache(None)
def heads():
    return read(HERE / "guard.json")["log"]


def deploy(tape, bare):
    ar = v.Rich(tape)
    path = list(tape.start)
    tape.obj.reset()
    cfg = v.bank()[bare][-1]
    n = ar.size + ar.half
    pivot = n + (54 - n) // 2
    while len(path) < 49:
        t = len(path) - ar.size
        if t in (0, ar.half):
            seen = {x for y, x in path}
            ar.action(
                0, path, t, [None if x in seen else x for x in tape.menu(path, t)]
            )
            feats = ar.views[tuple(path[ar.size :])][-1]
            if t == 0:
                p = v.verdict(cfg, feats, ())
            else:
                q = v.verdict(cfg, feats, (p,))
                d = v.predict43(path)
                k = d["raw"] if d["enabled"] else q * 5
                d.update(p=p, q=q, plan=k)
        l = p if len(path) < n else (k // 4 if len(path) < pivot else k % 4)
        path.append(play_step(ar, path, path, l)[0])
    assert n <= 49 and pivot <= 49
    x = state(path, n, d)
    stages = [ballot(r["model"], x) for r in heads()]
    a = stages[-1]
    if a:
        offer = offers()[a - 1]
        l = offer["law"]
        m = project(signs(path, n), offer["prog"])
    else:
        l = k % 4
        m = (1,) * (49 - n)
    result = finish(tape, path, n, ar.fixed, l, m, False)[0]
    return result, stages


def examine(tape, bare):
    outcome, stages = deploy(tape, bare)
    path, n, d, f = original(tape, bare)
    assert path[:49] == outcome[:49]
    paid = path[:49]
    seq = signs(paid, n)
    old = v.view(path)
    original44, _ = first.live(tape, bare)
    choices = [path]
    same = [path]
    for o in offers():
        l = o["law"]
        m = project(seq, o["prog"])
        choices.append(finish(tape, paid, n, f, l, m)[0])
        same.append(finish(tape, paid, n, f, l, (1,) * len(seq))[0])
    a = stages[-1]
    assert outcome == choices[a]
    y = v.view(outcome)
    if a:
        o = offers()[a - 1]
        law = o["law"]
        m = project(seq, o["prog"])
        hold = tuple(max(i, int(z < 0)) for z, i in zip(seq, m))
        held = finish(tape, paid, n, f, law, hold)[0]
        erased = finish(tape, paid, n, f, law, (0,) * len(seq))[0]
    else:
        m = (1,) * len(seq)
        held = erased = path
    work = list(paid[:n]) + [z for z, memory in zip(paid[n:], m) if memory]
    control = v.Rich(tape)
    other = dict(
        old=old,
        first=v.view(original44),
        visible=v.view(same[a]),
        protect=v.view(held),
        clear=v.view(erased),
        single=control.run(0, lambda z, _: v.base42(z))[0],
        predict=control.run(3, 3)[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        restart=v.retry(tape.row, tape.start, tape.seed),
    )
    return y, dict(
        n=n,
        prefix=len(tape.start),
        a=a,
        m=list(m),
        rank=list(seq),
        stages=stages,
        hidden_gain=sum(not k and z < 0 for k, z in zip(m, seq)),
        lost=int(v.diff(v.view(work), v.view(paid)) < 0),
        moved=int(outcome != same[a]),
        changed=int(outcome != path),
        reachable=[v.diff(v.view(t), old) for t in choices],
        effect=[v.diff(v.view(t), v.view(u)) for t, u in zip(choices, same)],
        delta={k: v.diff(y, z) for k, z in other.items()},
    )


def seal():
    assert first.seal() == read(DEV / "seal.json")
    files = (
        list(HERE.glob("*.py"))
        + [HERE / name for name in ("programs.json", "plan.md", "guard.json")]
        + [
            DEV / "seal.json",
            SRC / "escape44.json",
            SRC / "reserve44.py",
            SRC / "reserve44.md",
            SRC / "expiry44.json",
            SRC / "escape44.py",
            SRC / "expiry44.py",
        ]
    )
    return {
        p.relative_to(SRC)
        .as_posix(): v.sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def execute(job):
    tag, b = job
    assert seal() == read(HERE / "seal.json")
    f = v.policies()[0]
    doc = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            rows = []
            for i, task, s in panel.fresh(tag, b, off, flip):
                prior = v.play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    pair = []
                    for bare, model in enumerate((v.fixed(), v.BASELINE)):
                        a = v.base(f, prior, trip, model)[1]
                        v.query_meter(trip[0], len(a))
                        pair.append(examine(v.Tape(trip[0], a, s + 800 + j), bare))
                    rows.append(dict(i=i, j=j, main=pair[0][1], bare=pair[1][1]))
            key = f"{b}_{int(off)}_{int(flip)}"
            doc[key] = rows
            print("REOPEN44", tag, key, digest(rows), flush=True)
    path = HERE / f"{tag}{b}.json"
    if path.exists():
        assert read(path) == doc
    else:
        path.write_bytes(
            (json.dumps(doc, separators=(",", ":"), sort_keys=True) + "\n").encode()
        )


if __name__ == "__main__":
    if len(sys.argv) == 1:
        parallel(execute, [(t, b) for t in panel.SIZES for b in (0, 1)])
    elif sys.argv[1] == "seal":
        put(HERE / "seal.json", seal())
    else:
        execute((sys.argv[1], int(sys.argv[2])))
