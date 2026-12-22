"""Precommit first, then score all alternatives from the same state."""

from .policy import *
from .. import panels47 as panel
from ..merge46 import blind as older


@lru_cache(None)
def registry():
    return read(HERE / "updates.json"), read(HERE / "attacks.json")


def decisions(row):
    log, attack = registry()
    model = log[-1]["model"]
    ids = {
        k: assignment(model, row, k)
        for k in ("real", "blind", "withdraw", "opposite", "prior")
    }
    ids.update(
        {"turn" + str(i): assignment(p["model"], row) for i, p in enumerate(log)}
    )
    ids.update({k: assignment(attack[k], row) for k in ("extra", "unassisted")})
    x = row["x"]
    q = ids["real"] // 3
    for k in ("imitate", "refit"):
        ids[k] = 3 * q + choose(attack[k], x) if q else ids["real"]
    ids.update(
        old=0,
        early=1,
        late=2,
        v46b=(1 if x[39] > 16 else 2) if x else 0,
        timing=(1 + choose(log[-1]["timing"], x)) if x else 0,
    )
    if x:
        # Disable acquisition gate on both sides, and remove each addend.
        pay = row["obs"][1]
        u = measurements(row["r"], pay)
        ids["always"] = 3 + choose(model["route"], u)
        ids["first_only"] = 3 + (2 if u[9] > 2 else 0) if q else ids["real"]
        ids["second_only"] = 3 + (2 if u[12] > 2 else 0) if q else ids["real"]
    else:
        ids.update(always=0, first_only=0, second_only=0)
    return ids


def encode(ends):
    return hex(
        sum(
            1 << (30 * i + j)
            for i, y in enumerate(ends)
            for j, z in enumerate(ends)
            if v.diff(y, z) == 1
        )
    )


def probe(tape, route):
    weights = registry()[0][-1]["model"]
    state, path, slot, feedback = deploy(tape, route, weights)
    pay, n, law, f, r, pts, x = state
    y = v.view(path)
    if x:
        row, ends = audit(tape, state)
    else:
        row = dict(
            r=list(r),
            x=[],
            obs=[[] for _ in range(NQ)],
            y=[0] * 30,
            hits=[0] * 30,
            calls=0,
            el=0,
            ranks=[0] * 30,
        )
        ends = [y] * 30
    ids = decisions(row)
    assert slot == ids["real"] and ends[slot] == y and row["obs"][slot // 3] == feedback
    orig = last.prior.original(tape, route)[0]
    assert orig[:49] == pay and v.view(orig) == ends[0]
    old = older.live(tape, route, older.policies()["shared"])[0]
    ar = v.Rich(tape)
    out = dict(
        v46=v.view(old),
        rank=ar.run(0, 0)[0],
        predict=ar.run(3, 3)[0],
        single=ar.run(0, lambda z, _: v.base42(z))[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=v.retry(tape.row, tape.start, tape.seed),
    )
    out.update({k: ends[i] for k, i in ids.items()})
    return y, dict(
        **row,
        id=ids,
        win=encode(ends),
        prefix=len(tape.start),
        n=n,
        law=law,
        delta={k: v.diff(y, z) for k, z in out.items()},
        relative={k: v.diff(z, ends[0]) for k, z in out.items()},
    )


def seal():
    assert last.seal() == read(last.STORE / "seal.json")
    assert B.run() == read(SRC / "retest46.json")
    files = list(HERE.glob("*.py")) + [HERE / "plan.md", last.STORE / "seal.json"]
    files += [
        SRC / name
        for name in (
            "panels47.py",
            "panels47.md",
            "need47.py",
            "need47.json",
            "retest46.json",
            "meter47.py",
        )
    ]
    files += [
        HERE / (s + ".json")
        for s in ("advice", "sources", "proposals", "index", "updates", "attacks")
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
        print("OBS47", tag, k, digest(z), flush=True)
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
