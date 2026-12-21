"""Frozen generalization and retention experiments, with matched paid calls."""

from .temporal import *
from . import lab as runtime

FRESH30 = {
    "DAAG": dict(biomass=153, cps3=429, hurricNamed=94, nsw74demo=445),
    "Ecdat": dict(ACLEDpopGDP=234, Fatality=336, Forward=276, FriendFoe=227),
    "openintro": dict(cars04=428, cia_factbook=259, climate70=197, gdp_countries=654),
}
FIDS = [*range(1, 24), 25]
REPORTS = "origin model cycles retry learning lessons discovery parts programs self correction revision fixed plan policy".split()


def freeze30():
    preserved()
    files = (
        list(HOME.glob("*.py"))
        + [HOME / (s + ".json") for s in REPORTS]
        + [ROOT29 / "lock2.json"]
    )
    return {
        p.relative_to(HOME.parents[1])
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def new(tag, xy, off, rev):
    if tag == "tables":
        for i, (k, m) in enumerate(xy.items()):
            for j, s in product(range(2), [1, -1]):
                yield tag, k, off, Table(m, s), choices(
                    m[0].shape[1], 3040000 + 100 * i + 10 * j + s, off
                ), rev
        return
    ids, cls, dims, ins = (
        (FIDS, Bits, (36, 64), 29)
        if tag == "bits"
        else (range(1, 25), Black, (8, 10), 41)
    )
    for i, d, j in product(ids, dims, range(ins, ins + 2)):
        yield tag, str(i), off, cls(i, d, j), choices(
            d, 3050000 + i * 1000 + 10 * d + j, off
        ), rev


def series(tag, xy, off, day):
    flip = day in (3, 4)
    if tag == "tables":
        for i, (k, m) in enumerate(xy.items()):
            yield tag, k, off, Table(m, -1 if flip else 1), choices(
                m[0].shape[1], 3080000 + 100 * i + day, off
            ), False
        return
    ids, cls, d, ins = (
        (FIDS, Bits, 36, 31) if tag == "bits" else (range(1, 25), Black, 8, 43)
    )
    for i in ids:
        yield tag, str(i), off, cls(i, d, ins + int(flip)), choices(
            d, 3090000 + i * 100 + day, off
        ), False


def roll(f, row, history, plan):
    # Run the selected rule end to end. Only the previous returned state
    # survives. Charge the probe inside the same budget.
    task = row[3]
    paid = start(task, row[4], row[5])[0]
    X, Y = [rankvec(x) for y, x in paid], [scalar(y) for y, x in paid]
    move = 0
    if history is not None:
        flags = {}
        if plan[0]:
            k, pos = plan[0].split("_")
            pos = int(pos)
            x, y = history
            flags[plan[0]] = bool(
                interpret(tests()[k], X[:pos] + [x] + X[pos:], Y[:pos] + [y] + Y[pos:])
            )
        move = decide(plan, flags)
    state = history if move == 1 else []
    path = []
    for t in range(18):
        loss, x = paid[t]
        state, q, _ = step(f, rankvec(x), scalar(loss), t, state)
        if 13 <= t < 17:
            if t == 13 and move == 2:
                q = [z / 200 for z in history[0]]
            v, z = task.buy(q)
            paid.append((v, z))
            path.append(tuple(round(a, 8) for a in z))
    return dict(loss=task.finish(paid), path=path, memory=state, action=move)


def temporal(tag, xy, off):
    f, _, _, _ = policies()
    plan = read(HOME / "policy.json")
    rule = read(HOME / "plan.json")["rule"]["chosen"]
    seq = [list(series(tag, xy, off, i)) for i in range(6)]
    rows = defaultdict(list)
    stats = defaultdict(Counter)
    control = {}
    full = {}
    for day, dayrows in enumerate(seq):
        for r in dayrows:
            _, k, _, obj, d, rev = r
            v = execute30(f, r)
            if day:
                label = "change" if day == 3 else "return" if day == 5 else "same"
                u = control[k]
                warm = execute30(f, r, u["memory"])
                checked, signals = expose(f, r, u, v, rule, tests())
                pick = decide(plan["selected"], signals)
                action = [v, warm, checked][pick]
                test = roll(f, r, u["memory"], plan["selected"])
                if test["path"] != action["path"] or test["loss"] != action["loss"]:
                    raise ValueError("offline gate leaked")
                x, y = u["memory"]
                shuffled = execute30(f, r, [x[1:] + x[:1], y])
                stats[label].update(delta([warm], [v]))
                stats[label]["recheck"] += int(pick == 2)
                for arm, p in [
                    ("dynamic", plan["selected"]),
                    ("carry", ["", 1, 1]),
                    ("pay", ["", 2, 2]),
                ]:
                    full[k][arm] = roll(f, r, full[k][arm]["memory"], p)
                s = dict(
                    learned=full[k]["dynamic"]["loss"],
                    chain=full[k]["carry"]["loss"],
                    pay_chain=full[k]["pay"]["loss"],
                    cold=v["loss"],
                    previous=warm["loss"],
                    permuted=shuffled["loss"],
                    pay_one=checked["loss"],
                    one=action["loss"],
                )
                for rival in ["original", "near", "far", "equal"]:
                    s[rival] = solve(rival, obj, rev, off, d)[0]
                rows[label].append(s)
            else:
                full[k] = {a: v for a in ["dynamic", "carry", "pay"]}
            control[k] = v

    def summarize(arr):
        v = meanrow(arr)
        v["pairs"] = {}
        for a, b in [
            ("one", "pay_one"),
            ("previous", "cold"),
            ("pay_one", "cold"),
            ("previous", "permuted"),
            ("pay_chain", "cold"),
        ]:
            diffset = Counter(diff(u[a], u[b]) for u in arr)
            v["pairs"][a + " vs " + b] = [diffset[1], diffset[-1]]
        return v

    return dict(
        total=summarize(sum(rows.values(), [])),
        segments={k: summarize(v) for k, v in rows.items()},
        effects=stats,
    )


def inspect30(v, f, bad, w, a, rule, judge):
    X, Y = v["X"], v["Y"]
    stats = Counter()
    for x, y, m, q, o, g in observe(f, w, a, X, Y):
        if m != o or q != g:
            raise ValueError("patch failure")
    for x, y, m, q, o, g in observe(bad, w, a, X, Y):
        rep = witness(w, x, y, rule)
        stats["states"] += 1
        stats["inferred_reject_good"] += int(rep != o)
        stats["inferred_accept_bad"] += int(m != o and m == rep)
        stats["direct_reject_good"] += int(not interpret(judge, x, y, o))
        stats["direct_accept_bad"] += int(m != o and interpret(judge, x, y, m))
        stats["faults"] += int(m != o)
    return stats


def evaluate(tag, cache):
    if freeze30() != read(HOME / "freeze.json"):
        raise ValueError("changed")
    dst = HOME / (tag + ".json")
    data = dict(sources={})
    xy = {}
    if tag == "tables":
        data["sources"], xy = tables(
            cache, FRESH30, read(dst)["sources"] if dst.exists() else {}
        )
        print(len(xy), "accepted", flush=True)
    f, bad, w, a = policies()
    judge = decode(
        read(HOME / "revision.json")[read(HOME / "fixed.json")["oracle"]]["text"],
        "valid",
    )
    rule = read(HOME / "plan.json")["rule"]["chosen"]
    probes = read(HOME / "cycles.json")["experiments"]
    attacker = max(probes, key=lambda k: probes[k].get("path", -1))
    attack = decode(read(HOME / "model.json")[attacker]["text"], "challenge")
    engine = read(HOME28 / "induced.json")
    plan = compile_trace(engine)
    for off in [False, True]:
        units = defaultdict(list)
        summary = defaultdict(Counter)
        for rev in [False, True]:
            rows = list(new(tag, xy, off, rev))
            batch = Batch(rows)
            old = batch.play(read(ROOT29 / "choice.json")["selected"])
            revised = batch.play(read(ROOT29 / "revision.json")["chosen"])
            for r, r0, r1 in zip(rows, old, revised):
                _, name, _, obj, d, _ = r
                s = {
                    k: solve(k, obj, rev, off, d)[0]
                    for k in (
                        "original",
                        "chosen",
                        "near",
                        "far",
                        "equal",
                        "unconditional",
                    )
                }
                s.update(
                    v28=run_reduced(obj, d, rev, engine, plan)[0][0],
                    v29=r0["loss"],
                    revised=r1["loss"],
                )
                v = execute30(f, r)
                s["learned"] = v["loss"]
                summary["inspection"].update(inspect30(v, f, bad, w, a, rule, judge))
                alt = challenge(attack, v["prefix"])
                for k, q in [
                    ("fused", trial(bad, r)),
                    ("erase", trial(f, r, wipe=True)),
                    ("reorder", trial(f, r, change=alt)),
                ]:
                    summary[k].update(delta([v], [q]))
                    s[k] = q["loss"]
                units[name].append(s)
            print(tag, off, rev, len(rows), flush=True)
        total = meanrow(sum(units.values(), []))
        result = dict(
            total=total,
            units={k: meanrow(v) for k, v in units.items()},
            effects=summary,
            temporal=temporal(tag, xy, off),
        )
        if tag == "bits":
            result["unseen"] = meanrow(units["18"] + units["25"])
        data[str(off)] = result
        print(tag, off, total["mean"], result["temporal"]["total"]["pairs"], flush=True)
    put(dst, data)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HOME / "freeze.json", freeze30())
    elif sys.argv[1] in ("bits", "bbob", "tables"):
        evaluate(sys.argv[1], Path(sys.argv[2]))
    else:
        raise ValueError("unknown")
