"""Freeze three physical candidates at 52. No option may depend on a probe score."""

from .train import *
from .. import reserve49 as panel
from unittest.mock import patch


def seal():
    assert b.seal() == b.read(b.HERE / "seal.json")
    assert review49.run() == b.read(b.SRC / "review49.json")
    files = list(HOME.glob("*.py")) + [
        HOME / "log.json",
        HOME / "plan.md",
        b.HERE / "seal.json",
    ]
    files += [
        b.SRC / f
        for f in ("reserve49.py", "reserve49.md", "review49.py", "review49.json")
    ]
    return {
        p.relative_to(b.SRC).as_posix(): b.sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in sorted(files)
    }


def controllers():
    models = b.read(HOME / "log.json")[-1]["models"]
    return [
        (models["active"], k) for k in ("active", "zero", "one", "reverse", "skip")
    ] + [(models["open"], "active")]


def execute(tape, route, control):
    program, kind = control
    a, k, s = program
    state, pay, opts, x = b.init(tape, route)
    pay += (b.w.buy(tape, opts[a]),)
    mid = b.actions(tape, pay, state)[0]
    hand = schedule(k, mid)
    p = 0
    if hand:
        probe, left, right = hand
        p = left if kind == "skip" else probe
    pay += (b.w.buy(tape, mid[p]),)
    obs = b.observe(pay, mid)
    if not hand:
        target = b.actions(tape, pay, state)[0][0]
        choice = 0
    else:
        if kind == "skip" or kind == "one":
            second = right
        elif kind == "zero":
            second = left
        else:
            second = right if b.bits(tuple(obs))[s] ^ int(kind == "reverse") else left
        target = mid[second]
        choice = 4 + second
    pay += (b.w.buy(tape, target),)
    b.v.query_meter(tape.row, 54 - len(tape.start))
    assert len(pay) == len(set(t for _, t in pay)) == 54
    return b.v.view(pay), 32 * a + 8 * p + choice, obs, x


def job(pair):
    with patch.object(b, "execute", execute):
        b.collect(panel, *pair, HOME, controllers, "RETAIN49")


if __name__ == "__main__":
    if sys.argv[1:] == ["seal"]:
        b.put(HOME / "seal.json", seal())
    else:
        assert seal() == b.read(HOME / "seal.json")
        if len(sys.argv) > 1:
            job((sys.argv[1], int(sys.argv[2])))
        else:
            b.w.parallel(job, [(t, q) for t in panel.SIZES for q in range(2)])
