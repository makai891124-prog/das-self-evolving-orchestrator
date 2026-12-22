"""Post-test reversal audit. Both counter-orders are determined at purchase 52."""

from .renew51 import blind as u
from collections import Counter
from pathlib import Path
import sys

t = u.t
r = u.r


def precommit(ctx):
    _, pay, mid, _, mat, probes, _ = ctx
    probe = probes[1]
    occupied = {p for _, p in pay} | {probe}
    saved = t.f.propose(mat, t.gene(), occupied, None)
    follow = t.f.propose((list(probe), mat[1]), t.gene(), occupied, None)
    assert saved and follow and saved not in occupied and follow not in occupied
    return probe, saved, follow


def reverse(tape, ctx, z):
    pay = ctx[1]
    probe, saved, follow = precommit(ctx)
    assert ctx[-1] == z["root"]
    # First independent run in a precommitted reverse order.
    # The new score of either reversed point is never used to choose a route.
    left = t.b.w.buy(tape, saved)
    anchor = t.b.w.buy(tape, probe)
    t.v.query_meter(tape.row, 54 - len(tape.start))
    path = pay + (left, anchor)
    assert len(set(z for _, z in path)) == 54
    tape.obj.reset()
    right = t.b.w.buy(tape, follow)
    second = t.b.w.buy(tape, probe)
    t.v.query_meter(tape.row, 2)
    assert anchor == second and len(set(z for _, z in pay + (right, second))) == 54
    opts, signal, _ = t.branch(tape, ctx, anchor)
    assert signal == z["late"][1] and opts[3] == saved and opts[5] == follow
    tape.obj.reset()
    default = t.b.w.buy(tape, ctx[-2][0])
    t.v.query_meter(tape.row, 1)
    best = t.v.view(pay)

    def first(p):
        return min(best, p[0])

    a, b, c, d = [first(p) for p in (anchor, left, right, default)]
    y = z["y"]
    m = z["alias"]
    assert t.b.codes([a, d, best, min(a, b), min(a, c)]) == t.b.codes(
        [z["stage"][1], z["stage"][0], z["initial"], y[10], y[12]]
    )
    strict = 12 if a < best - 1e-9 else 10
    assert m[3 + strict] == m[3 + 8] and y[strict] == y[8]
    bridge = z["stage"][1] > z["stage"][0] and y[z["actual"]] < min(y[:7] + z["old"])
    hit = z["actual"] in (10, 12) and bridge
    if hit:
        assert t.v.diff(b if z["actual"] == 10 else c, d) > 0
    # Can a *single*, nonadaptive ordering reverse the apparent loss?
    return [
        int(k)
        for k in (
            hit,
            hit and t.v.diff(b, d) > 0,
            hit and t.v.diff(c, d) > 0,
            t.v.diff(b, d),
            t.v.diff(c, d),
            t.v.diff(a, d),
            t.v.diff(
                min(b, c) if saved != follow else min(a, b),
                min(a, b if z["actual"] == 10 else c),
            ),
            b == c,
        )
    ]


def job(pair):
    tag, i = pair
    data = t.read(u.HOME / f"{tag}{i}.json")
    rows = []
    for (_, key, h, j, bare), tape in t.b.w.episodes(u.panel, tag, i):
        for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
            z = data[key][h * 4 + j][t.ARMS[arm]]
            assert z["actual"] in (10, 12)
            q = reverse(tape, t.prefix(tape, route), z)
            rows.append([z["id"], q])
    print("REVERSE51", tag, i, len(rows), t.digest(rows), flush=True)
    return rows


def run():
    waves = t.b.w.parallel(job, [(tag, i) for tag in r.TAGS for i in range(2)])
    data = sum(waves, [])
    result = {"n": len(data), "digests": [t.digest(rows) for rows in waves]}
    for bit, name in enumerate(("native", "mirror")):
        out = {}
        for arm, a in enumerate(t.ARMS):
            idx = [(i, q) for i, q in data if i[-1] == arm and int(i[2][-1]) == bit]
            cols = list(zip(*(q for i, q in idx)))
            out[a] = dict(
                n=len(idx),
                bridges=sum(cols[0]),
                saved=sum(cols[1]),
                walk=sum(cols[2]),
                saved_at53=r.wl(cols[3]),
                walk_at53=r.wl(cols[4]),
                probe_at53=r.wl(cols[5]),
                skip_probe=r.wl(cols[6]),
                ties=sum(cols[7]),
                witnesses=[i for i, q in idx if q[0]],
            )
        result[name] = out
    return result


if __name__ == "__main__":
    ans = run()
    t.put(r.ROOT / "reverse51.json", ans)
    print(
        "confirmed",
        ans["n"],
        {k: v for k, v in ans["native"]["main"].items() if k != "witnesses"},
    )
