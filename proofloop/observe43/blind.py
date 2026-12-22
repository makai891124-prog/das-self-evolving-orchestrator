"""Deploy before forking. A single paid timeline for the controller and separate retrospective forks."""

from .train import *
from .. import panels43 as tasks43
from ..reversal42 import transfer as predecessor


@lru_cache(None)
def policy():
    return read(HERE / "genes.json")["columns"], read(HERE / "weights.json")


def predict43(a):
    cols, w = policy()
    x = encode(observe(cols, *arrays(raw(a))))
    assert min(x) > -4000000
    stages = w["stages"]
    last = stages[-1]
    actions = [select43(s["models"]["self"], x) for s in stages]
    return dict(
        raw=actions[-1],
        enabled=select43(last["gate"], x),
        stages=actions,
        attack=select43(last["models"]["self"], x, w["attack"]),
        outcome=select43(last["models"]["outcome"], x),
        removed=select43(last["models"]["removed"], x),
        future=select43(last["models"]["future"], x),
    )


def deploy(ar, bare):
    cfg = bank()[bare][-1]
    h = ar.half
    pivot = h + (len(ar.t.vectors) - h) // 2
    decisions = {}

    def choose(a, t, opts):
        if t in (0, h):
            ar.action(0, a, t, opts)
            f = ar.views[tuple(a[ar.size :])][-1]
            if t == 0:
                decisions["p"] = verdict(cfg, f, ())
            else:
                d = predict43(a)
                old = verdict(cfg, f, (decisions["p"],))
                decisions.update(
                    d,
                    q=old,
                    plan=d["raw"] if d["enabled"] else old * 5,
                    progress=select43(
                        policy()[1]["stages"][-1]["models"]["progress"],
                        [0] * len(policy()[0]) + [f[16]],
                    ),
                )
        law = (
            decisions["p"]
            if t < h
            else (decisions["plan"] // 4 if t < pivot else decisions["plan"] % 4)
        )
        return ar.action(law, a, t, opts)

    hist, log = ar.t.paid(choose, save=True)
    query_meter(ar.t.row, 54 - ar.size)
    assert len(hist) == 54
    return hist, decisions


def experimental(tape, bare):
    hist, d = deploy(Rich(tape), bare)
    ar = Rich(tape)
    p, q = d["p"], d["q"]
    old, states, laws, moves, _ = ar.run(p, q, True)
    assert laws == [p, q]
    paid = hist[: ar.size + ar.half]
    r, mid, grid = compare(ar, paid, p, q, old, moves, True)
    k = d["plan"]
    assert tuple(hist) == tuple(grid[k])
    assert old == view(grid[5 * q])
    # Every other precommitted strategy uses the same objective budget.
    vals = [view(a) for a in grid]
    y = vals[k]
    controls = dict(
        old=old,
        stay=vals[p * 5],
        rank=ar.run(0, 0)[0],
        single=ar.run(0, lambda f, prior: base42(f))[0],
        local=view(extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=retry(tape.row, tape.start, tape.seed),
        simple=view(tape.paid(tape.default)[0]),
    )
    for i, title in enumerate(("stable", "commit", "predict"), 1):
        controls[title] = ar.run(i, i)[0]
    for name in ("raw", "attack", "outcome", "removed", "progress", "future"):
        controls[name] = vals[d[name]]
    controls["same_tail"] = vals[q * 4 + k % 4]
    controls["same_middle"] = vals[k // 4 * 4 + q]
    controls["best"] = min(vals)
    del d["p"], d["q"]
    return y, dict(
        **r,
        **d,
        prefix=ar.size,
        delta={key: diff(y, z) for key, z in controls.items()},
        ungated={
            key: diff(controls["raw"], controls[key])
            for key in ("old", "single", "rank")
        },
        legacy=diff(old, controls["single"]),
        timeline=[diff(vals[j], old) for j in d["stages"]],
    )


def seal43():
    assert predecessor.seal() == read(REV / "seal.json")
    files = list(HERE.glob("*.py")) + [
        HERE / "plan.md",
        SRC / "panels43.py",
        SRC / "panels43.md",
        REV / "seal.json",
        SRC / "conflict42.json",
        SRC / "retest42.json",
    ]
    files += [
        HERE / (n + ".json")
        for n in (
            "advice",
            "sources",
            "generated",
            "meter",
            "genes",
            "matrix",
            "weights",
        )
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, b):
    assert seal43() == read(HERE / "seal.json")
    f = policies()[0]
    table = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            rows = []
            for i, task, s in tasks43.fresh(tag, b, off, flip):
                prior = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    pair = []
                    for bare, model in enumerate((fixed(), BASELINE)):
                        a = base(f, prior, trip, model)[1]
                        query_meter(trip[0], len(a))
                        pair.append(experimental(Tape(trip[0], a, s + 800 + j), bare))
                    rows.append(
                        dict(
                            i=i,
                            j=j,
                            main=pair[0][1],
                            bare=pair[1][1],
                            prefix_change=diff(pair[0][0], pair[1][0]),
                        )
                    )
            key = f"{b}_{int(off)}_{int(flip)}"
            table[key] = rows
            print("OBSERVE43", tag, key, digest(rows), flush=True)
    path = HERE / f"{tag}{b}.json"
    payload = json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n"
    if path.exists():
        assert read(path) == table
    else:
        path.write_bytes(payload.encode())


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with ProcessPoolExecutor(max_workers=9) as pool:
            jobs = [pool.submit(run, t, b) for t in tasks43.SIZES for b in range(2)]
            for j in jobs:
                j.result()
    elif sys.argv[1] == "seal":
        put(HERE / "seal.json", seal43())
    else:
        run(sys.argv[1], int(sys.argv[2]))
