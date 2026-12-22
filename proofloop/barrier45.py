"""Complete visibility lattice on v44's 52 spent native v37 double-win opportunities.

Bit i of a mask means hide paid observation n+i+1 from policy input for all
five remaining calls. The real ledger, duplicate filter, and clock never rewind.
Reporting code only needs the standard library. Replay needs the v44 environment.
"""

from collections import Counter
from pathlib import Path
import json
import argparse
from . import retest44 as archive


def bits(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def minimal(values):
    S = set(values)
    return sorted(m for m in S if not any(t != m and t & m == t for t in S))


def lattice(wins, gains):
    # Project onto hidden improving trials after existential choice of other
    # trials. This projection need not be upward closed.
    masks = {m for l, m in wins}
    if not masks:
        return None
    core = min(masks)
    for m in masks:
        core &= m
    hot = minimal([m & gains for m in masks])
    common = core & gains
    # Each blocker lists trials whose joint retention rules out EVERY win.
    blocks = minimal(
        b for b in range(gains + 1) if b & gains == b and all(b & m for m in hot)
    )
    assert [bits(b)[0] for b in blocks if b.bit_count() == 1] == bits(common)
    return dict(
        winners=len(wins),
        masks=len(masks),
        core=core,
        gain_core=common,
        minimal_all=minimal(masks),
        minimal_gains=hot,
        blockers=blocks,
        min_hidden=min(m.bit_count() for m in masks),
        min_gains=min(m.bit_count() for m in hot),
        min_hide_one=any(m.bit_count() == 1 and bool(m & gains) for m in masks),
        needs_non_gain=all(m & ~gains for m in masks),
    )


def double(cell):
    return cell[0] == cell[1] == 1


def diagnose(r):
    grid = r["grid"]
    g = sum(1 << i for i, z in enumerate(r["rank"]) if z < 0)
    width = len(r["rank"])
    assert len(grid) == 4 and all(len(v) == 2**width for v in grid)
    assert all(v[0][1] == 0 for v in grid)
    winners = [
        (l, m) for l, col in enumerate(grid) for m, v in enumerate(col) if double(v)
    ]
    by_law = {l: [(u, m) for u, m in winners if u == l] for l in range(4)}
    assert winners
    for a, (l, m) in enumerate(r["programs"], 1):
        assert grid[l][m][:2] == [r["old"][a], r["visible"][a]]
    offered = sorted({(l, m) for l, m in r["programs"] if double(grid[l][m])})
    assert offered
    strict = all(m & g for _, m in offered)
    a = r["chosen"]
    used = bool(a and tuple(r["programs"][a - 1]) in offered)
    tests = []
    # Local one-at-a-time restorations are different from global necessity.
    for law, m in offered:
        for j in bits(m):
            bit = 1 << j
            restored = m ^ bit
            direct = grid[law][restored]
            if double(direct):
                kind = "survives"
            elif any(not (s & ~restored) for _, s in by_law[law]):
                kind = "restore_more"
            elif any(not s & bit for _, s in by_law[law]):
                kind = "remask"
            elif any(not s & bit for _, s in winners):
                kind = "change_law"
            else:
                kind = "necessary"
            tests.append(
                dict(
                    law=law,
                    hidden=m,
                    index=j,
                    gain=bool(g & bit),
                    direct=direct[:2],
                    result=kind,
                )
            )
    # A strict test fixes a stronger reference across all law choices.
    stronger = [(l, m) for l, m in winners if grid[l][m][2] == 1]
    clean = [(l, m) for l, m in winners if grid[l][m][3] == grid[l][0][3] == 0]
    incumbent = sum(1 << j for j in r["best"])
    assert (not incumbent) == (not g)
    forced_drop = bool(incumbent) and all(
        m & incumbent == incumbent for _, m in winners
    )
    # Comparing against the very same law throughout, does removing MORE
    # trials always preserve a win? Keep one concrete edge if it does not.
    edge = next(
        (
            [l, m, m | (1 << j)]
            for l, m in winners
            for j in range(width)
            if not (m >> j) & 1 and not double(grid[l][m | (1 << j)])
        ),
        None,
    )
    return dict(
        gains=g,
        required_before=strict,
        used=used,
        original_wins=[list(pair) for pair in offered],
        full=lattice(winners, g),
        same_offered_laws=lattice(
            [(l, m) for l, m in winners if any(u == l for u, x in offered)], g
        ),
        laws=[lattice(by_law[l], g) for l in range(4)],
        restorations=tests,
        all_visible_control=lattice(stronger, g),
        no_fallback=lattice(clean, g),
        must_drop_best=forced_drop,
        nonmonotone=edge,
    )


def simple_summary(z):
    nodes = [r["full"] for r in z]
    modes = Counter()
    for d in nodes:
        if not d["min_gains"]:
            kind = "none"
        elif d["gain_core"] and d["gain_core"].bit_count() >= 2:
            kind = "several_common"
        elif d["gain_core"]:
            kind = "one_common"
        else:
            kind = "alternative"
        modes[kind] += 1
    laws = [r["same_offered_laws"] for r in z]
    tests = [s for r in z for s in r["restorations"] if s["gain"]]

    def classify(name):
        return dict(
            n=sum(r[name] is not None for r in z),
            forced=sum(int(bool(r[name] and r[name]["min_gains"])) for r in z),
        )

    def decision(r):
        if not r["chosen"]:
            return "abstain"
        _, m = r["programs"][r["chosen"] - 1]
        if not m:
            return "visible"
        return "gain" if m & r["gains"] else "non_gain"

    return dict(
        n=len(z),
        deployed=dict(Counter(decision(r) for r in z)),
        converted=sum(r["used"] for r in z),
        targets=len({(t, k[0], i, j) for t, k, i, j in (r["key"] for r in z)}),
        groups=len({(t, k[0], i) for t, k, i, j in (r["key"] for r in z)}),
        forced=sum(bool(d["min_gains"]) for d in nodes),
        causes=dict(modes),
        min_gains=dict(Counter(str(d["min_gains"]) for d in nodes)),
        min_hidden=dict(Counter(str(d["min_hidden"]) for d in nodes)),
        common=dict(Counter(str(d["gain_core"].bit_count()) for d in nodes)),
        can_hide_only_one_gain=sum(d["min_hide_one"] for d in nodes),
        must_also_hide_non_gain=sum(d["needs_non_gain"] for d in nodes),
        must_drop_best=sum(r["must_drop_best"] for r in z),
        needs_several_gain_trials=sum(d["min_gains"] >= 2 for d in nodes),
        alternative_minimal_sets=sum(len(d["minimal_gains"]) >= 2 for d in nodes),
        required_with_original_laws=sum(bool(d["min_gains"]) for d in laws),
        stronger=classify("all_visible_control"),
        no_fallback=classify("no_fallback"),
        nonmonotone=sum(bool(r["nonmonotone"]) for r in z),
        by_law=[
            dict(
                n=sum(bool(r["laws"][l]) for r in z),
                forced=sum(bool(r["laws"][l] and r["laws"][l]["min_gains"]) for r in z),
            )
            for l in range(4)
        ],
        old_winning_pairs=sum(len(r["original_wins"]) for r in z),
        one_restored=dict(
            n=len(tests),
            by=dict(Counter(s["result"] for s in tests)),
            vs_old=archive.count(s["direct"][0] for s in tests),
            vs_visible=archive.count(s["direct"][1] for s in tests),
        ),
        winner_pairs=sum(d["winners"] for d in nodes),
    )


def summarize(rows):
    selected = [r for r in rows if r["required_before"]]
    enforced = [r for r in selected if r["full"]["min_gains"]]
    assert len(rows) == 52 and len(selected) == 31 and sum(r["used"] for r in rows) == 2
    assert all(x in selected for x in rows if x["full"]["min_gains"])
    return dict(
        all=simple_summary(rows),
        prior31=simple_summary(selected),
        remaining=simple_summary(enforced),
    )


def verify_tail(api, tape, paid, n, fixed, law, hidden):
    # Reconstruct the whole prefix of visible trials at each step separately.
    # In particular the true paid count, not this reconstruction, indexes time.
    tape.obj.reset()
    real = list(paid)
    known = {x for y, x in paid}
    ar = api.v.Arena(tape)
    ar.fixed = fixed
    fallback = 0
    for c in range(49, 54):
        work = [
            item
            for j, item in enumerate(real)
            if j < n or j >= 49 or not hidden & (1 << (j - n))
        ]
        t = c - len(tape.start)
        menu = tape.menu(work, t)
        opts = [None if x in known else x for x in menu]
        k = ar.action(law, work, t, opts)
        x = opts[k]
        if x is None:
            fallback += 1
            x = tape.replace(real, t)
        y, got = tape.obj.buy(list(x))
        assert tuple(got) == x and x not in known
        real.append((y, x))
        known.add(x)
    api.v.query_meter(tape.row, 5)
    assert len(real) == len(known) == 54
    return tuple(real), fallback


def measure(api, key, tape, row, cost):
    v = api.v
    deployed, stages = api.deploy(tape, 0)
    cost["deploy_tail"] += 54 - len(tape.start)
    path, n, d, f = api.original(tape, 0)
    cost["legacy_tail"] += 54 - len(tape.start)
    assert n == row["n"] and stages == row["stages"] and deployed[:49] == path[:49]
    paid = path[:49]
    rank = api.signs(paid, n)
    assert list(rank) == row["rank"]
    diff = v.diff
    inc = v.view(paid[:n])
    assert all(
        (z < 0) == (diff(y, inc) > 0) for z, (y, x) in zip(rank, paid[n:], strict=True)
    )
    best = [
        j
        for j, (y, x) in enumerate(paid[n:])
        if diff(y, inc) > 0 and diff(y, v.view(paid)) == 0
    ]

    def hidden(keep):
        return sum(1 << j for j, k in enumerate(keep) if not k)

    programs = [[o["law"], hidden(api.project(rank, o["prog"]))] for o in api.offers()]
    a = row["a"]
    chosen = programs[a - 1] if a else [d["plan"] % 4, 0]
    assert hidden(row["m"]) == chosen[1]
    score = []
    for l in range(4):
        cells = []
        for m in range(2 ** len(rank)):
            keep = tuple(int(not m & (1 << j)) for j in range(len(rank)))
            result, b = api.finish(tape, paid, n, f, l, keep)
            cost["mask_grid"] += 5
            confirm, miss = verify_tail(api, tape, paid, n, f, l, m)
            cost["second_pass"] += 5
            assert result == confirm and miss == b and result[:49] == paid
            if [l, m] == chosen:
                assert deployed == result
            if l == d["plan"] % 4 and not m:
                assert result == path
            cells.append([v.view(result), b])
        score.append(cells)
    strongest = min(col[0][0] for col in score)
    old = v.view(path)
    assert diff(strongest, old) >= 0
    grid = [
        [
            [diff(y, old), diff(y, col[0][0]), diff(y, strongest), fallback]
            for y, fallback in col
        ]
        for col in score
    ]
    record = dict(
        key=key,
        n=n,
        rank=list(rank),
        best=best,
        programs=programs,
        chosen=a,
        old=row["reachable"],
        visible=row["effect"],
        grid=grid,
    )
    return {**record, **diagnose(record)}


def run():
    from .reopen44 import check as api

    assert api.seal() == archive.load(archive.Q / "seal.json")
    assert archive.run() == archive.load(archive.ROOT / "retest44.json")
    sheet, _ = archive.unpack()
    f = api.v.policies()[0]
    rows = []
    cost = Counter()
    scanned = 0
    for (t, k), rs in sheet.items():
        b, off, flip = map(int, k.split("_"))
        if flip:
            continue
        for i, task, s in api.panel.fresh(t, b, bool(off), False):
            prior = None
            for j in range(4):
                r = rs[4 * i + j]["main"]
                scanned += 1
                if not any(
                    a == e == 1
                    for a, e in zip(r["reachable"], r["effect"], strict=True)
                ):
                    continue
                if prior is None:
                    pilot = task(0, 0)
                    prior = api.v.play(f, pilot, None, 0, False)[0]
                    api.v.query_meter(pilot, 18)
                    cost["pilot"] += 18
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                x = api.v.base(f, prior, trip, api.v.fixed())[1]
                api.v.query_meter(trip[0], len(x))
                assert len(x) == r["prefix"]
                cost["prefix"] += len(x)
                rows.append(
                    measure(
                        api, [t, k, i, j], api.v.Tape(trip[0], x, s + 800 + j), r, cost
                    )
                )
        print("barrier", t, k, scanned, len(rows), flush=True)
    assert scanned == 512
    assert cost["mask_grid"] == cost["second_pass"] == 32960
    return dict(scanned=scanned, cost=dict(cost), summary=summarize(rows), records=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Recompute the diagnosis from the signed grid without calling solvers.",
    )
    args = parser.parse_args()
    file = Path(__file__).with_suffix(".json")
    if args.verify:
        data = archive.load(file)
        rows = data["records"]
        for r in rows:
            assert all(r[k] == v for k, v in diagnose(r).items())
        assert data["summary"] == summarize(rows)
        assert len({tuple(r["key"]) for r in rows}) == 52
        assert (
            sum(len(c) for r in rows for c in r["grid"]) * 5
            == data["cost"]["mask_grid"]
            == data["cost"]["second_pass"]
        )
    else:
        data = run()
        if not file.exists():
            file.write_bytes(
                (
                    json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
                ).encode()
            )
        assert data == archive.load(file)
    print(data["summary"]["prior31"], data["cost"])
