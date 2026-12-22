"""Forensic replay on the released v43 native main panel only. No training.

An intervention at c has paid exactly c observations, including the two old
initial designs. It inherits their order and original generator clock. Each
candidate ends after exactly 54 distinct paid points on its own history.
"""

from collections import Counter
from pathlib import Path
import json

from . import review43 as receipts


def support(r, i):
    return {
        j
        for j, v in enumerate(r["counts"][i]["viable"])
        if v and not r["fallback"][4 * i + j]
    }


def expanded(r):
    q = r["q"]
    inside = support(r, q)
    return [
        i
        for i, c in enumerate(r["counts"])
        if inside < support(r, i)
        and c["clean"] > r["counts"][q]["clean"]
        and min(c["versus"]) >= 0
        and max(c["versus"]) > 0
    ]


def credit(old, key, r, valid, grid):
    # Is the selected law really new? Did another law already offer this endpoint?
    q = r["q"]
    i, j = divmod(r["plan"], 4)
    a, b = divmod(r["raw"], 4)

    def added(h):
        return sorted(support(r, h) - support(r, q)) if h in valid else []

    def winner(u, v):
        return min(grid[4 * u + v], key=lambda p: p[0])[1]

    chosen = grid[4 * i + j]
    baseline = old.view(grid[5 * q])
    extras = [4 * h + x for h in valid for x in added(h)]
    assert extras and all(old.diff(old.view(grid[z]), baseline) > 0 for z in extras)
    reason = (
        "no_proposal"
        if a not in valid
        else "veto" if not r["enabled"] else "used" if j in added(i) else "other_tail"
    )
    assert (i in valid) == (reason in ("used", "other_tail"))
    clean_extra = max(r["score"][z] for z in extras)
    local = [r["score"][4 * i + x] for x in added(i)]
    assert old.diff(old.view(grid[r["raw"]]), baseline) == r["ungated"]["old"]
    assert old.diff(
        min(old.view(grid[z]) for z in extras), old.view(chosen)
    ) == receipts.sign(clean_extra - r["score"][r["plan"]])
    if local:
        assert old.diff(
            min(old.view(grid[4 * i + x]) for x in added(i)), old.view(chosen)
        ) == receipts.sign(max(local) - r["score"][r["plan"]])
    return dict(
        key=key,
        reason=reason,
        old_rule=q,
        available=valid,
        extra=extras,
        raw=r["raw"],
        plan=r["plan"],
        raw_uses=b in added(a),
        raw_win=r["ungated"]["old"],
        win=r["delta"]["old"],
        best_extra=receipts.sign(clean_extra - r["score"][r["plan"]]),
        same_middle_extra=(
            receipts.sign(max(local) - r["score"][r["plan"]]) if local else None
        ),
        same_endpoint=any(winner(i, x) == winner(i, j) for x in added(i)),
        matches_old_endpoint=any(winner(i, j) == winner(q, x) for x in support(r, q)),
        old_supported=j in support(r, q) and j in support(r, i),
        clean_here=j in support(r, i),
        direct_win=old.diff(old.view(chosen), baseline),
    )


def attribution(cases):
    def dist(data, field):
        return receipts.count(row[field] for row in data)

    assert all(z["direct_win"] == z["win"] for z in cases)
    by = {}
    for reason in ("no_proposal", "veto", "other_tail", "used"):
        s = [r for r in cases if r["reason"] == reason]
        out = dict(
            n=len(s),
            actual=dist(s, "win"),
            raw=dist(s, "raw_win"),
            raw_uses=sum(r["raw_uses"] for r in s),
            best_extra=dist(s, "best_extra"),
        )
        if reason in ("other_tail", "used"):
            out["best_extra_same_middle"] = dist(s, "same_middle_extra")
            for field in (
                "same_endpoint",
                "matches_old_endpoint",
                "old_supported",
                "clean_here",
            ):
                out[field] = sum(r[field] for r in s)
        by[reason] = out
    return dict(
        n=len(cases),
        actual=dist(cases, "win"),
        distinct_targets=len(
            {(t, k[0], i, j) for t, k, i, j in (s["key"] for s in cases)}
        ),
        strict=sum(r["reason"] in ("used", "other_tail") for r in cases),
        used=by["used"]["n"],
        by=by,
    )


def rescue(old, tape, key, r, path, grid, cost):
    # Method A: continue a real, already paid v43 prefix with walk. Method B
    # replays every candidate from the initial design with Tape.paid instead.
    a, b = old.Rich(tape), old.Rich(tape)
    n, pivot = r["n"], r["pivot"]
    first, tail = divmod(r["plan"], 4)
    p, q = r["p"], r["q"]
    baseline = old.view(grid[5 * q])

    def original(t):
        return p if t < n else first if t < pivot else tail

    assert old.diff(old.view(path), baseline) == -1
    prefix, log = old.walk(a, tape.start, n, p)
    assert prefix == path[:n]
    cost["walk_prime"] += len(log)
    timeline = []
    late = []
    for c in range(n, 54):
        ranks = []
        falls = []
        unique = set()

        def validate(x, y, result, replacements):
            # x from c to the original pivot (if any), y thereafter.
            def choose(hist, t, opts):
                if t in (0, b.half):
                    b.action(0, hist, t, opts)
                h = len(hist)
                law = original(h) if h < c else x if h < pivot else y
                return b.action(law, hist, t, opts)

            check, steps = tape.paid(choose, save=True)
            assert check == result and result[:c] == path[:c]
            assert replacements == sum(int(u[1]) for u in steps[c - b.size :])
            cost["independent_replay"] += len(steps)
            score = old.diff(old.view(result), baseline)
            if c >= pivot:
                # Keep complete edits on the scarce examples that recover
                # after all four pivot commitments would have failed.
                edits = []
                for idx in range(c, 54):
                    inc = min(result[:idx], key=lambda v: v[0])[1]
                    value, point = result[idx]
                    generator, rep, _ = steps[idx - b.size]
                    edits.append(
                        dict(
                            paid=idx,
                            generator=generator,
                            replaced=bool(rep),
                            coordinates=[
                                z for z, (u, v) in enumerate(zip(inc, point)) if u != v
                            ],
                            loss=float(value),
                        )
                    )
                late.append(
                    dict(
                        c=c,
                        law=y,
                        outcome=score,
                        best=float(old.view(result)),
                        changes=edits,
                    )
                )
            ranks.append(score)
            falls.append(replacements)
            unique.add(tuple(point for _, point in result[c:]))
            if c == n:
                assert result == grid[4 * x + y]
            if c == pivot:
                assert result == grid[4 * first + y]
            if (x == first or c >= pivot) and y == tail:
                assert result == path

        for i in range(4):
            half, part = old.walk(a, path[:c], pivot if c < pivot else 54, i)
            cost["cut_search"] += len(part)
            if c >= pivot:
                validate(i, i, half, sum(v for k, v in part))
            else:
                for j in range(4):
                    candidate, last = old.walk(a, half, 54, j)
                    cost["cut_search"] += len(last)
                    validate(i, j, candidate, sum(v for k, v in part + last))
        cost["alternatives"] += len(ranks)
        uniform = ranks[::5] if c < pivot else ranks
        assert len(uniform) == 4
        keep = 4 * first + tail if c < pivot else tail
        assert ranks[keep] == -1
        timeline.append(
            dict(
                c=c,
                results=ranks,
                fallback=falls,
                unique=len(unique),
                one=max(uniform),
                original_law=uniform[q],
                pivot_allowed=max(ranks),
                clean=max([z for z, u in zip(ranks, falls) if not u] + [-1]),
            )
        )
    at_pivot = timeline[pivot - n]["one"]
    s = r["score"]
    assert at_pivot == receipts.sign(max(s[4 * first : 4 * first + 4]) - s[5 * q])
    assert timeline[0]["original_law"] == 0
    witness = None
    if at_pivot < 0 and any(s["outcome"] >= 0 for s in late):
        # Compare the same successful law at neighboring cuts.
        saved = {s["law"] for s in late if s["outcome"] >= 0}
        witness = dict(
            old=float(baseline),
            actual=float(old.view(path)),
            paid_best=[float(old.view(path[:i])) for i in range(pivot, 55)],
            counterfactuals=[s for s in late if s["law"] in saved],
        )
    return dict(
        key=key,
        n=n,
        pivot=pivot,
        p=p,
        q=q,
        plan=r["plan"],
        at_pivot=at_pivot,
        witness=witness,
        records=timeline,
    )


def gaps(times):
    return [b for a, b in zip(times, times[1:]) if b > a + 1]


def intervals(rows, method, threshold):
    # For the exact-switch question a gap may be followed by recovery. If doing
    # nothing until a later time is allowed, use the suffix union of these sets.
    deadlines = Counter()
    delays = Counter()
    returned = []
    after = 0
    for r in rows:
        times = [s["c"] for s in r["records"] if s[method] >= threshold]
        end = times[-1] if times else None
        deadlines[str(end) if times else "none"] += 1
        delays[str(end - r["pivot"]) if times else "none"] += 1
        if gaps(times):
            returned.append([r["key"], times])
        after += int(any(t > r["pivot"] for t in times))
    return dict(
        n=len(rows),
        last=dict(deadlines),
        relative=dict(delays),
        after_pivot=after,
        never=deadlines["none"],
        returns=len(returned),
        return_targets=len({(t, k[0], i, j) for (t, k, i, j), times in returned}),
        reappearances=returned,
    )


def report(losses):
    out = {}
    for name, records in (
        ("all", losses),
        ("pivot_defeat", [r for r in losses if r["at_pivot"] < 0]),
    ):
        grades = receipts.count(r["at_pivot"] for r in records)
        v = dict(n=len(records), pivot=grades)
        v["distinct_targets"] = len(
            {(t, k[0], i, j) for t, k, i, j in (r["key"] for r in records)}
        )
        v["time_profile"] = {
            str(c): receipts.count(
                s["pivot_allowed"] for r in records for s in r["records"] if s["c"] == c
            )
            for c in range(min(r["n"] for r in records), 54)
        }
        for method in ("original_law", "one", "pivot_allowed", "clean"):
            v[method] = dict(
                save=intervals(records, method, 0), win=intervals(records, method, 1)
            )
        out[name] = v
    return out


def replay():
    # Keep receipt-only analysis importable without the numerical stack.
    from .observe43 import blind as old

    table, bodies = receipts.extract()
    checks = receipts.load(receipts.HERE / "remote.json")
    assert table == {(t, k): d for chunk in checks.values() for t, k, d in chunk}
    assert old.seal43() == receipts.load(receipts.HERE / "seal.json")
    fixed = receipts.load(receipts.ROOT / "ceiling43.json")["0_main"]["full"]
    totals = Counter()
    cost = Counter()
    f = old.policies()[0]
    credits = []
    losses = []
    for (t, key), rows in bodies.items():
        batch, off, flip = map(int, key.split("_"))
        if flip:
            continue
        for i, task, s in old.tasks43.fresh(t, batch, bool(off), False):
            prior = None
            for j in range(4):
                archive = rows[4 * i + j]
                assert (archive["i"], archive["j"]) == (i, j)
                info = archive["main"]
                eligible = expanded(info)
                lost = info["delta"]["old"] < 0
                totals.update(n=1, available=int(bool(eligible)), lost=int(lost))
                if not lost and not eligible:
                    continue
                totals["replayed"] += 1
                if prior is None:
                    row0 = task(0, 0)
                    prior = old.play(f, row0, None, 0, False)[0]
                    old.query_meter(row0, 18)
                    cost["history"] += 18
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                x = old.base(f, prior, trip, old.fixed())[1]
                old.query_meter(trip[0], len(x))
                assert len(x) == info["prefix"]
                tape = old.Tape(trip[0], x, s + 800 + j)
                path, d = old.deploy(old.Rich(tape), 0)
                assert all(d[k] == info[k] for k in d)
                cost["deployment"] += 54
                a = old.Rich(tape)
                p, q = info["p"], info["q"]
                before, _, _, moves, _ = a.run(p, q, True)
                cost["reference"] += 54 - len(x)
                grid_info, _, grid = old.compare(
                    a, path[: info["n"]], p, q, before, moves, True
                )
                assert all(grid_info[k] == info[k] for k in grid_info)
                assert (
                    grid[info["plan"]] == path
                    and old.diff(old.view(path), before) == info["delta"]["old"]
                )
                cost["grid"] += info["queries"]
                label = [t, key, i, j]
                if eligible:
                    credits.append(credit(old, label, info, eligible, grid))
                if lost:
                    losses.append(rescue(old, tape, label, info, path, grid, cost))
        print(t, key, dict(totals), flush=True)
    result = attribution(credits)
    ranges = report(losses)
    assert (
        (totals["n"], len(losses), ranges["all"]["pivot"])
        == (fixed["n"], fixed["lost"], fixed["tail_after_loss"])
        == (1120, 40, [5, 23, 12])
    )
    assert (
        (len(credits), result["strict"], result["used"])
        == (fixed["exists"], fixed["strict"], fixed["adopted"])
        == (222, 14, 5)
    )
    assert ranges["pivot_defeat"]["n"] == 23
    assert cost["cut_search"] > 0
    return dict(
        totals=totals,
        cost=cost,
        attribution=result,
        bounds=ranges,
        losses=losses,
        opportunities=credits,
    )


if __name__ == "__main__":
    result = replay()
    p = Path(__file__).with_suffix(".json")
    if not p.exists():
        p.write_bytes(
            (json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )
    assert result == receipts.load(p)
    print(result["attribution"], result["cost"])
