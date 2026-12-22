"""Realize chosen plans online. The feedback branch observes one purchased scalar."""

from .train import *
from .. import reserve48 as panel


@lru_cache(None)
def library():
    return read(HOME / "cycles.json")


def live(tape, route, rule):
    state = base.start(tape, route)
    if previous.preempt(state):
        path = state[0]
        for _ in range(5):
            path += (buy(tape, base.move(tape, path, state, 1)),)
        s = []
        plan = -1
        idx = 3
    else:
        _, path, pts, sig = prepare(tape, route, state)
        s = expand(sig) if sig else []
        plan = choose(rule, s) if s else 0
        first = PLANS[plan][0]
        score = v.view(path)
        path += (buy(tape, pts[first]),)
        idx = resolve(plan, v.diff(v.view(path), score))
        x = pts[1 - first] if idx == 2 else base.move(tape, path, state, 0)
        path += (buy(tape, x),)
    assert len(path) == len(set(z for _, z in path)) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return path, plan, idx, s


def audit_arm(tape, route):
    last = library()[-1]["models"]
    outcomes = {}
    for k in ("active", "forceF", "forceL"):
        path, plan, idx, s = live(tape, route, last[k]["rule"])
        outcomes[k] = (v.view(path), plan, idx, s)
    # Rerun the first trial in full, with identical early and reference policies.
    _, r = previous.probe(tape, route)
    R = r["rel"]
    ids = r["id"]
    assert r["s"] == s
    plans = {
        k: choose(m["rule"], s) if s else (-1 if r["early"] else 0)
        for k, m in last.items()
    }
    plans.update(
        {
            f"step{i}": (
                choose(o["models"]["active"]["rule"], s) if s else plans["active"]
            )
            for i, o in enumerate(library())
        }
    )
    chosen = {k: terminal(p, R) if p >= 0 else 3 for k, p in plans.items()}
    for k, (val, plan, idx, S) in outcomes.items():
        assert (plan, idx, S) == (plans[k], chosen[k], s)
        assert v.diff(val, outcomes["active"][0]) == r["pair"][idx][chosen["active"]]
    # Feedback disabled without changing the first point or the opportunity cost.
    for k in ("forceF", "forceL"):
        a = plans[k]
        for j in (0, 1):
            chosen[k + str(j)] = resolve(a, j) if a >= 0 else 3
        if a >= 0:
            g = R[1 + 2 * PLANS[a][0]][0]
            chosen[k + "reverse"] = resolve(a, 1 - g)
        else:
            chosen[k + "reverse"] = 3
    chosen.update(
        {
            k: ids[k]
            for k in (
                "first",
                "late",
                "both",
                "read",
                "direct",
                "real",
                "previous",
                "fixed",
                "joint",
                "start",
            )
        }
    )
    assert chosen["active"] == chosen["direct"] == chosen["single"] == chosen["blind"]
    current = outcomes["active"][0]
    ar = v.Rich(tape)
    ext = dict(
        stump=ar.run(0, lambda z, _: v.base42(z))[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=v.retry(tape.row, tape.start, tape.seed),
    )
    d = {k: r["pair"][chosen["active"]][a] for k, a in chosen.items()}
    d.update({k: v.diff(current, val) for k, val in ext.items()})
    r["plans"] = plans
    r["chosen"] = chosen
    r["duels"] = d
    return current, r


def seal():
    assert previous.seal() == read(HERE / "seal.json")
    assert review48.run() == read(SRC / "review48.json")
    files = list(HOME.glob("*.py")) + [
        HOME / "plan.md",
        HOME / "cycles.json",
        HERE / "seal.json",
    ]
    files += [
        SRC / k
        for k in (
            "reserve48.py",
            "reserve48.md",
            "review48.py",
            "review48.json",
            "calibration48.json",
        )
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, batch):
    assert seal() == read(HOME / "seal.json")
    table = {}
    for (t, key, i, j, bare), tape in episodes(panel, tag, batch):
        if not bare:
            full, x = audit_arm(tape, 0)
        else:
            cut, y = audit_arm(tape, 0)
            legacy, z = audit_arm(tape, 1)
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
        print("OPTION48", tag, k, digest(z), flush=True)
    p = HOME / f"{tag}{batch}.json"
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
        put(HOME / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
