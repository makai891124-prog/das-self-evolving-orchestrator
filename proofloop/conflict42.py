"""Post-hoc finite obstructions for any deterministic rule using the specified readout alone."""

from .review42 import *
from .retest42 import B


def obstruction(follow, side):
    classes = defaultdict(list)
    for t in SIZES:
        if side and t == "bbob":
            continue
        for b in (0, 1):
            for k, data in load((B if follow else L) / f"{t}{b}.json").items():
                if int(k[-1]) != side:
                    continue
                for row in data:
                    r = row["main"] if follow else row
                    p, q = r["laws"]
                    # Comparable choice in study A is stable vs prediction. In study B it is stay vs any switch.
                    if follow:
                        v = max(r["options"][j] for j in range(4) if j != p)
                    else:
                        v = r["delta"]["inverted"] * (1 if p != q else -1)
                        if p != q:
                            assert v == r["delta"]["stay"]
                    key = (t, k, row["i"], p, r["mid"])
                    classes[key].append([row["j"], v])
    cert = []
    for key, members in classes.items():
        gain = [j for j, v in members if v > 0]
        harm = [j for j, v in members if v < 0]
        if gain and harm:
            cert.append(
                dict(
                    key=list(key),
                    change=gain,
                    stay=harm,
                    forced=min(len(gain), len(harm)),
                )
            )
    return dict(
        groups=len(classes),
        collisions=len(cert),
        minimum=sum(r["forced"] for r in cert),
        cases=cert,
    )


def witness():
    from .resolve42.blind import (
        policies,
        play,
        fresh42,
        base,
        fixed,
        Arena,
        Tape,
        choose,
        heads,
        view,
        extend,
        diff,
    )

    data = obstruction(False, 0)
    entry = next(
        e for e in data["cases"] if e["key"][3] != (1 if e["key"][4] <= 1 else 3)
    )
    tag, k, i, p, readout = entry["key"]
    b, off, m = map(int, k.split("_"))
    _, task, s = next(v for v in fresh42(tag, b, bool(off), False) if v[0] == i)
    f = policies()[0]
    prior = play(f, task(0, 0), None, 0, False)[0]
    result = []
    for action in ("change", "stay"):
        j = entry[action][0]
        trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
        a = base(f, prior, trip, fixed())[1]
        ar = Arena(Tape(trip[0], a, s + 800 + j))
        y, state, laws, moves, _ = choose(ar, heads()["full"])
        assert laws[0] == p and laws[1] != p and state[1][16] == readout
        alt, _, _, log, _ = ar.run(p, p, True)
        assert moves[: ar.half] == log[: ar.half] and diff(y, alt) == (
            1 if action == "change" else -1
        )
        local = view(extend(trip[0], a, "near", ar.t.seed)[0])
        fmt = lambda x: float(f"{x:.8g}")
        result.append(
            dict(
                j=j,
                optimal_in_pair=action,
                change=fmt(y),
                stay=fmt(alt),
                local=fmt(local),
                moves=moves,
                alternative=log,
                midpoint=state[1],
            )
        )
    return dict(group=entry, branches=result)


if __name__ == "__main__":
    out = {
        k: [obstruction(f, m) for m in range(2)]
        for k, f in [("first", False), ("second", True)]
    }
    out["witness"] = witness()
    p = ROOT / "conflict42.json"
    if not p.exists():
        p.write_text(json.dumps(out, indent=1) + "\n", encoding="utf8")
    assert out == load(p)
    for key in ("first", "second"):
        print(key, [(e["collisions"], e["minimum"]) for e in out[key]])
