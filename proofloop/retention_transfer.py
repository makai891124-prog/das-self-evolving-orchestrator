"""Reopen the failed invariances only after v29 scored. Re-certify, then freeze
a second transfer panel. The sealed v29 policy and its scores never change."""

from .retention.blind import *
from .retention import cells
from unittest.mock import patch
from itertools import chain


def equivariant(p):
    # The hidden state may transport a change of origin through either
    # register. Synthesize the coefficients, including the empty-state base.
    X, Y, A, B, H, T, I = z.Ints("X Y A B H T I")
    ok = []
    for da, db in product([-1, 0, 1], repeat=2):
        for first in [True, False]:
            a, b, t = (z.IntVal(0), z.IntVal(0), z.IntVal(0)) if first else (A, B, T)
            e, f, q = symbolic(p, X, Y, a, b, t, I)
            u, v, w = symbolic(
                p,
                X,
                Y + H,
                a if first else A + da * H,
                b if first else B + db * H,
                t,
                I,
            )
            s = z.Solver()
            s.add(T >= 1, I >= 0, X >= -1000, X <= 1000)
            s.add(
                *[
                    z.And(r >= -CAP, r <= CAP)
                    for r in (Y, Y + H, A, B, A + da * H, B + db * H)
                ]
            )
            s.add(z.Or(e + da * H != u, f + db * H != v, q != w))
            r = s.check()
            if r == z.unknown:
                raise ValueError("inconclusive")
            if r == z.sat:
                break
        else:
            ok.append([da, db])
    return ok


def missing(cache):
    # Localize the missing signed witness on the reopened first test.
    data = read(ROOT29 / "tables.json")
    xy = tables(cache, PANELS29, data["sources"])[1]
    choice = read(ROOT29 / "choice.json")
    p = choice["selected"]
    records = defaultdict(set)
    issues = []
    for off, rev in product([False, True], repeat=2):
        batch = Batch(list(panel("tables", xy, off, rev)))
        live = batch.play(p, record=True)
        for j in range(13):
            trial = batch.play(p, mask=[[j]] * len(live))
            for i, (a, b) in enumerate(zip(live, trial)):
                sign = diff(a["loss"], b["loss"])
                if sign:
                    records[j].add((off, rev, i, batch.rows[i][1], sign))
        for index, h in enumerate(choice["changes"]):
            for i, (a, b) in enumerate(zip(live, batch.play(p, offset=h))):
                if a["path"] != b["path"]:
                    issues.append(
                        [
                            off,
                            rev,
                            i,
                            index,
                            batch.rows[i][1],
                            len(
                                trim(
                                    a["prefix"] + [a["last"][0]],
                                    read(ROOT29 / "cuts.json")["rules"],
                                )
                            ),
                        ]
                    )
    allkeys = set.union(*records.values())
    unseen = allkeys - set().union(*(records[j] for j in choice["cover"]))
    if len(unseen) != sum(data[f]["hist"]["missed"] for f in ("True", "False")):
        raise ValueError("lost witness")
    more = next(
        q
        for n in range(14)
        for q in combinations(range(13), n)
        if unseen <= set().union(*(records[j] for j in q))
    )
    return dict(
        shift_failures=issues,
        missed=sorted(unseen),
        expanded=sorted(set(choice["cover"]) | set(more)),
    )


def repair(cache):
    if read(ROOT29 / "freeze.json") != seal():
        raise ValueError("unsealed")
    failure = missing(cache)
    if not failure["shift_failures"]:
        raise ValueError("no trigger")
    p = read(ROOT29 / "choice.json")["selected"]
    if equivariant(p):
        raise ValueError("unsound")
    variants = list(entries(p))
    slots = [sorted({v[j] for v in variants}) for j in range(len(p))]
    batch = Batch(fitrows(cache))
    original = batch.play(p)
    valid = []
    for q in product(*slots):
        law = equivariant(q)
        if law:
            tests = delta(original, batch.play(q))
            valid.append(dict(program=q, coefficient=law, old_vs_new=tests))
    key = lambda r: (r["old_vs_new"]["path"], sum(map(len, r["program"])), r["program"])
    picked = min(valid, key=key)["program"]
    post = dict(
        reopened=failure,
        scanned=len(list(product(*slots))),
        valid=valid,
        chosen=picked,
        certified=certify(picked),
    )
    print(failure["missed"], len(valid), picked, post["certified"])
    put(ROOT29 / "revision.json", post)


def locks():
    paths = [Path(__file__), ROOT29 / "freeze.json", ROOT29 / "revision.json"] + [
        ROOT29 / (v + ".json") for v in ["tables", "bbob", "bits"]
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in paths
    }


def conflict(scores, rules):
    # Search an ordering of the distinct reward levels for which
    # no certified cut applies. Ties are expanded in acquisition order.
    values = sorted(set(scores), reverse=bool(rules["y"]["lt"]))

    def visit(path, rest):
        if not rest:
            return path
        for v in rest:
            if path and rules["y"]["lt" if path[-1] < v else "gt"]:
                continue
            nxt = visit(path + [v], [w for w in rest if w != v])
            if nxt:
                return nxt
        return None

    if rules["y"]["eq"]:
        raise ValueError("ties may synchronize")
    out = visit([], values)
    if not out:
        raise ValueError("no stress ordering")
    return sorted(range(len(scores)), key=lambda i: out.index(scores[i]))


def ordered(task, d, rev):
    paid, arms = start(task, d, rev)
    seq = conflict([scalar(y) for y, x in paid], RULE)
    if sorted(seq) != list(range(14)):
        raise ValueError("permutation")
    return [paid[k] for k in seq], arms


def extra(off, rev, day):
    # Independent IOH families. Square even dimension, multiple of 5.
    for i in range(19, 25):
        for j in range(4):
            seed = 2990000 + i * 100 + j * 10 + day
            yield "new", str(i), off, Bits(i, 100, 25 + int(day >= 2)), choices(
                100, seed, off
            ), rev


def generalize():
    global RULE
    if seal() != read(ROOT29 / "freeze.json") or locks() != read(ROOT29 / "lock2.json"):
        raise ValueError("unsealed")
    data = read(ROOT29 / "revision.json")
    choice = read(ROOT29 / "choice.json")
    p = data["chosen"]
    if not equivariant(p):
        raise ValueError("loss of transport")
    old = choice["selected"]
    RULE = certify(old)
    engine = read(HOME28 / "induced.json")
    plan = compile_trace(engine)
    rep = {}
    for off in (False, True):
        byname = defaultdict(list)
        checks = defaultdict(Counter)
        for rev in [False, True]:
            last = None
            for day in range(3):
                batch = Batch(list(extra(off, rev, day)))
                cold = batch.play(p)
                orig, st = batch.play(old, continuation=True)
                checks["revision_vs_frozen"].update(delta(cold, orig))
                if day:
                    checks["carry"].update(delta(batch.play(old, seed=last), orig))
                for j, h in enumerate(choice["changes"]):
                    checks["shift" + str(j)].update(
                        delta(cold, batch.play(p, offset=h))
                    )
                witnesses = set()
                oldset = set()
                newset = set()
                for index in range(13):
                    gone = batch.play(p, mask=[[index]] * len(cold))
                    found = {
                        (i, diff(a["loss"], b["loss"]))
                        for i, (a, b) in enumerate(zip(cold, gone))
                        if diff(a["loss"], b["loss"])
                    }
                    witnesses.update(found)
                    if index in choice["cover"]:
                        oldset.update(found)
                    if index in data["reopened"]["expanded"]:
                        newset.update(found)
                checks["single_packet"].update(
                    total=len(witnesses), original=len(oldset), revised=len(newset)
                )
                # Identical previous state, targets, paid observation multiset and budget.
                # Offline reordering affects only delivery to the cell.
                with patch.object(cells, "start", ordered):
                    stress = batch.play(p)
                    prev = batch.play(old)
                    checks["order"].update(delta(cold, stress))
                    for j, h in enumerate(choice["changes"]):
                        checks["old_hostile_shift" + str(j)].update(
                            delta(prev, batch.play(old, offset=h))
                        )
                        checks["new_hostile_shift" + str(j)].update(
                            delta(stress, batch.play(p, offset=h))
                        )
                    if day:
                        arm = "same" if day == 1 else "changed"
                        checks[arm].update(delta(batch.play(old, seed=last), prev))
                for r, o, q, w in zip(batch.rows, orig, cold, stress):
                    _, k, _, task, d, _ = r
                    val = {
                        a: solve(a, task, rev, off, d)[0]
                        for a in [
                            "original",
                            "near",
                            "far",
                            "equal",
                            "unconditional",
                            "chosen",
                        ]
                    }
                    byname[k].append(
                        dict(
                            learned=q["loss"],
                            frozen=o["loss"],
                            stress=w["loss"],
                            v28=run_reduced(task, d, rev, engine, plan)[0][0],
                            **val
                        )
                    )
                last = st
        total = meanrow(sum(byname.values(), []))
        rep[str(off)] = dict(
            total=total,
            checks=checks,
            families={k: meanrow(v) for k, v in byname.items()},
        )
        print(off, total["mean"], dict(checks), flush=True)
    put(ROOT29 / "transfer.json", rep)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        repair(Path(sys.argv[2]))
        put(ROOT29 / "lock2.json", locks())
    elif sys.argv[1] == "test":
        generalize()
    else:
        raise ValueError("phase")
