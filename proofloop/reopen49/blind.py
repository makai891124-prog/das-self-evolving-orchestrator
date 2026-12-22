"""Executable final-purchase policies. No policy reads other arms."""

from .train import *
from .. import checkpoints49 as panel
import sys
import json
from unittest.mock import patch


def seal():
    assert r.h.seal() == b.read(r.h.HOME / "seal.json")
    assert r.run() == b.read(b.SRC / "retest49.json")
    files = list(ROOT.glob("*.py")) + [
        ROOT / "models.json",
        ROOT / "plan.md",
        r.h.HOME / "seal.json",
    ]
    files += [
        b.SRC / f
        for f in (
            "checkpoints49.py",
            "checkpoints49.md",
            "retest49.py",
            "retest49.json",
            "ceiling49.py",
            "ceiling49.json",
        )
    ]
    return {
        p.relative_to(b.SRC).as_posix(): b.sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in sorted(files)
    }


LIVE = ("combined", "prior", "fresh", "reserve", "model")


def execute(tape, route, rule):
    state, pay, opts, x = b.init(tape, route)
    pay += (b.w.buy(tape, opts[0]),)
    mid = b.actions(tape, pay, state)[0]
    pay += (b.w.buy(tape, mid[0]),)
    obs = b.observe(pay, mid)
    pts = b.last(tape, pay, state, mid)
    j = act(rule, observations(x, obs, pts))
    pay += (b.w.buy(tape, pts[j]),)
    b.v.query_meter(tape.row, 54 - len(tape.start))
    assert len(pay) == len(set(t for _, t in pay)) == 54
    return b.v.view(pay), j, obs, x


def job(pair):
    tag, batch = pair
    models = b.read(ROOT / "models.json")[-1]["models"]
    routes = [models[s] for s in LIVE]
    table = {}
    with patch.object(b, "execute", execute):
        for (_, key, i, j, bare), tape in b.w.episodes(panel, tag, batch):
            if not bare:
                rec = {}
                outcomes = []
            for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
                z, y = b.score(tape, route, routes)
                z["id"] = [12 + batch, tag, key, i, j, arm]
                rec[b.ARMS[arm]] = z
                outcomes.append(y)
            if bare:
                rec["front"] = [b.v.diff(a, c) for a, c in zip(outcomes, outcomes[1:])]
                table.setdefault(key, []).append(rec)
    for key, rows in table.items():
        print("REOPEN49", tag, key, b.digest(rows), flush=True)
    path = ROOT / f"{tag}{batch}.json"
    if path.exists():
        assert b.read(path) == table
    else:
        path.write_bytes(
            (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


if __name__ == "__main__":
    if sys.argv[1:] == ["seal"]:
        b.put(ROOT / "seal.json", seal())
    else:
        assert seal() == b.read(ROOT / "seal.json")
        if len(sys.argv) > 1:
            job((sys.argv[1], int(sys.argv[2])))
        else:
            b.w.parallel(job, [(t, q) for t in panel.SIZES for q in range(2)])
