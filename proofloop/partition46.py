"""Finite action certificates and grouped refutations on the spent v45b panel.
Only the Python standard library and archived signed receipts are needed.
"""

from collections import Counter, defaultdict
from itertools import combinations
from operator import and_
from functools import reduce
import json
from pathlib import Path
from . import retest45 as archive

ALL = (1 << 1024) - 1
A = range(4)


def indices(x):
    while x:
        i = x & -x
        yield i.bit_length() - 1
        x ^= i


def prefix(mask, h):
    # Bit j marks the existence of some allowed completion of prefix j.
    if h == 5:
        return mask
    n = 4 ** (5 - h)
    block = (1 << n) - 1
    return sum(1 << j for j in range(4**h) if (mask >> (j * n)) & block)


def count(values):
    c = Counter(values)
    return [c[1], c[-1], c[0]]


def static(law, r):
    return (
        law,
        len(r),
        min(r),
        max(r),
        sum(r),
        sum(z < 0 for z in r),
        r.index(min(r)),
        r[-1],
        len(set(r)),
        sum(a > b for a, b in zip(r, r[1:])),
    )


def read():
    assert archive.run() == archive.load(archive.ROOT / "retest45.json")
    table, _ = archive.unpack()
    summary = archive.load(archive.ROOT / "collision45.json")["main"]
    # Order has 100 cells. The archived witnesses already force a split into
    # 101, the published total. Hence no other order cell could split on shape.
    split = {}
    for item in summary["cases"]:
        for v in (item["left"], item["right"]):
            idx = (v["t"], v["key"], v["i"], v["j"])
            assert split.setdefault(idx, tuple(v["shape"])) == tuple(v["shape"])
    data = []
    for (t, k), rows in table.items():
        if k[-1] != "0":
            continue
        for q in rows:
            r = q["main"]
            idx = (t, k, q["i"], q["j"])
            w, l = int(r["win"], 16), int(r["loss"], 16)
            c = r["codes"]["joint"]
            s = prefix(w, 1)
            safe = prefix(ALL ^ l, 1)
            order = (r["law"], tuple(r["r"]))
            data.append(
                dict(
                    id=idx,
                    unit=(t, k[0], q["i"]),
                    domain=t,
                    order=order,
                    cell=(order, split.get(idx)),
                    w=w,
                    l=l,
                    chosen=c,
                    s=s,
                    x=static(*order),
                    delta=r["delta"],
                    rel=r["relative"],
                    retain=tuple(s >> m & 1 for m in A),
                    ceiling=tuple((s >> m & 1) - int(not safe >> m & 1) for m in A),
                    pulse=tuple(archive.value(w, l, 256 * m) for m in A),
                )
            )
    winners = [r for r in data if r["w"]]
    assert len(data) == 480 and len(winners) == 109
    assert set(split) <= {r["id"] for r in winners}
    for name, kind in [("order", "order"), ("cell", "both")]:
        counts = Counter(x[name] for x in winners)
        stats = summary["stats"][kind]
        assert (
            len(counts) == stats["cells"]
            and sum(v == 1 for v in counts.values()) == stats["singleton"]
        )
    return data, winners


def maximal(xs):
    keep = []
    for k in sorted(set(xs), key=lambda v: (-v.bit_count(), v)):
        if all(k & u != k for u in keep):
            keep.append(k)
    return keep


def cover(M):
    # At each branch keep inclusion-minimal obligations and maximal covers.
    # The answers are independently checked by direct membership below.
    m = max(q.bit_length() for q in M)
    C = 2**m - 1
    U = 2 ** len(M) - 1
    cols = [sum(1 << i for i, r in enumerate(M) if r >> j & 1) for j in range(m)]

    def solve(left, budget):
        if not left:
            return []
        if budget <= 0:
            return None
        rows = {C ^ M[i]: i for i in indices(left)}
        needed = sum(1 << rows[k] for k in maximal(rows))
        inverse = {s & needed: j for j, s in enumerate(cols) if s & needed}
        accepted = sum(1 << inverse[v] for v in maximal(inverse))
        bounds = seen = 0
        rows = sorted(indices(needed), key=lambda i: (M[i] & accepted).bit_count())
        for i in rows:
            c = M[i] & accepted
            if not seen & c:
                seen |= c
                bounds += 1
        if bounds > budget:
            return None
        options = sorted(
            indices(M[rows[0]] & accepted),
            key=lambda j: -(cols[j] & needed).bit_count(),
        )
        for j in options:
            a = solve(left & ~cols[j], budget - 1)
            if a is not None:
                return [j] + a
        return None

    for k in range(1, len(M) + 1):
        h = solve(U, k)
        if h is not None:
            assert all(any(t >> j & 1 for j in h) for t in M)
            return h
    raise ValueError("no cover")


def disjoint(M, n):
    edges = [sum(1 << i for i, y in enumerate(M) if not x & y) for x in M]

    def go(candidates, n):
        if n == 0:
            return []
        if candidates.bit_count() < n:
            return
        for i in sorted(
            indices(candidates), key=lambda j: -(candidates & edges[j]).bit_count()
        ):
            candidates ^= 1 << i
            others = go(candidates & edges[i], n - 1)
            if others is not None:
                return [i] + others

    return go((1 << len(M)) - 1, n)


def certificate(data, winners, h):
    allowed = [prefix(x["w"], h) for x in winners]
    cells = defaultdict(list)
    for x, s in zip(winners, allowed, strict=True):
        cells[x["cell"]].append(s)
    obligations = [reduce(and_, q) for q in cells.values()]
    # Add separate non-loss obligations on 371 unlabelled-by-shape rows.
    obligations += [prefix(ALL ^ x["l"], h) for x in data if not x["w"]]
    assert all(obligations)
    menu = cover(obligations)
    lower = disjoint(allowed, len(menu))
    assert lower and not any(allowed[i] & allowed[j] for i, j in combinations(lower, 2))
    # Verify the upper witness on every row directly against the old bitmaps.
    n = 4 ** (5 - h)
    block = (1 << n) - 1
    for x in data:
        ok = x["w"] or (ALL ^ x["l"])
        assert any((ok >> (n * j)) & block for j in menu)

    def best(x):
        offset = x["chosen"] // n * n
        return int(bool((x["w"] >> offset) & block)) - int(
            (x["l"] >> offset) & block == block
        )

    order = defaultdict(list)
    for x in data:
        order[x["order"]].append(prefix(x["w"] or (ALL ^ x["l"]), h))
    return dict(
        steps=h,
        menu=[list(archive.ALL[n * j][:h]) for j in menu],
        lower=[winners[i]["id"] for i in lower],
        supports=len(set(allowed)),
        order_conflicts=sum(not reduce(and_, q) for q in order.values()),
        deployed_prefix=count(map(best, data)),
        best_constant=max(sum(s >> i & 1 for s in allowed) for i in range(4**h)),
    )


def exact(winners):
    stats = Counter()
    forced = []
    for x in winners:
        train = [r for r in winners if r["unit"] != x["unit"]]
        group = [r for r in train if r["cell"] == x["cell"]]

        def score(data):
            return tuple(sum(r["retain"][j] for r in data) for j in A)

        global_values = score(train)
        local = score(group)
        g = global_values.index(max(global_values))
        m = local.index(max(local))
        better = max(A, key=lambda j: (local[j], global_values[j]))
        assert better == g == 2
        key = "hit" if group else "fallback"
        stats[key] += 1
        stats[key + "_held"] += x["retain"][m]
        stats[key + "_global"] += x["retain"][g]
        if group and not x["retain"][m]:
            assert len(set(local)) == 1
            forced.append(x["id"])
    assert (stats["fallback"], stats["hit_held"] + stats["fallback_held"]) == (104, 73)
    return dict(counts=dict(stats), tie_errors=forced)


def conflict(data, winners):
    # Pairwise overlap is insufficient even among actual nonempty supports.
    bymask = {x["s"]: x["id"] for x in winners}
    triple = next(
        q
        for q in combinations(sorted(bymask), 3)
        if all(a & b for a, b in combinations(q, 2)) and not reduce(and_, q)
    )

    def witness(x):
        return dict(
            id=x["id"],
            support=list(indices(x["s"])),
            forced_loss=[i for i, z in enumerate(x["ceiling"]) if z < 0],
        )

    examples = [
        [witness(x), witness(y)]
        for x, y in combinations(data, 2)
        if x["order"] == y["order"]
        and bool(x["w"]) != bool(y["w"])
        and not any(
            x["ceiling"][i] == int(bool(x["w"]))
            and y["ceiling"][i] == int(bool(y["w"]))
            for i in A
        )
    ]
    return dict(
        pairwise_only=[dict(id=bymask[m], support=list(indices(m))) for m in triple],
        win_vs_nonloss=examples,
    )


def report(data, modes):
    def tally(name, filter_rows=lambda x: True):
        return count(
            x[name][m] for x, m in zip(data, modes, strict=True) if filter_rows(x)
        )

    return dict(
        choice=[modes.count(j) for j in A],
        ideal_tail=tally("ceiling"),
        read_tail=tally("pulse"),
        no_opportunity=tally("ceiling", lambda r: not r["w"]),
    )


def select(data, target):
    # Exhaust every subset of the ten inherited static scalars. Each fold
    # optimizes on its own training cases, including non-winners. All scores
    # are integer sums. Subtraction below removes the entire held-out fold.
    scores = [r[target] for r in data]
    folds = defaultdict(list)
    for i, x in enumerate(data):
        for k in (x["unit"], x["domain"]):
            folds[k].append(i)
    folds[None] = []

    def sums(ids):
        a = b = c = d = 0
        for i in ids:
            u, v, w, z = scores[i]
            a += u
            b += v
            c += w
            d += z
        return a, b, c, d

    def sub(x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])

    total = sums(range(len(data)))
    global_order = {
        k: sorted(A, key=sub(total, sums(group)).__getitem__, reverse=True)
        for k, group in folds.items()
    }
    best = {}
    for m in sorted(range(1024), key=int.bit_count):
        keep = list(indices(m))
        cells = defaultdict(list)
        labels = []
        for i, x in enumerate(data):
            key = tuple(x["x"][j] for j in keep)
            cells[key].append(i)
            labels.append(key)
        values = {k: sums(c) for k, c in cells.items()}
        full = sum(map(max, values.values()))
        for fold, held in folds.items():
            change = defaultdict(list)
            for i in held:
                change[labels[i]].append(i)
            adj = {k: sub(values[k], sums(ids)) for k, ids in change.items()}
            fit = full + sum(max(v) - max(values[k]) for k, v in adj.items())
            if fold in best and best[fold][0] >= fit:
                continue
            order = global_order[fold]
            groups = change if held else cells
            counts = adj if held else values
            modes = {
                i: max(order, key=counts[k].__getitem__)
                for k, ids in groups.items()
                for i in ids
            }
            best[fold] = fit, m, modes
    out = {}
    for name in ("in_sample", "unit", "domain"):
        chosen = [best[None if name == "in_sample" else x[name]] for x in data]
        actions = [v[2][i] for i, v in enumerate(chosen)]
        if name == "in_sample":
            assert (
                sum(s[i] for s, i in zip(scores, actions, strict=True)) == best[None][0]
            )
        out[name] = dict(
            report(data, actions), distinct_models=len({t[1] for t in chosen})
        )
    out["fields"] = list(indices(best[None][1]))
    return out


def run():
    data, winners = read()
    result = dict(
        groups=len({x["unit"] for x in data}),
        winning_groups=len({x["unit"] for x in winners}),
        matched=exact(winners),
        counterexamples=conflict(data, winners),
        certificate=[certificate(data, winners, h) for h in range(1, 6)],
        constant=[report(data, [j] * len(data)) for j in A],
        joint=report(data, [r["chosen"] // 256 for r in data]),
    )
    result["training"] = {k: select(data, k) for k in ("retain", "ceiling", "pulse")}
    result["paired"] = {
        k: dict(
            joint_vs_control=count(x["delta"][k] for x in data),
            control_vs_original=count(x["rel"][k] for x in data),
            same_label=count(
                x["delta"][k] for x in data if x["rel"]["joint"] == x["rel"][k]
            ),
        )
        for k in ("old", "single", "global_best", "fixed_anchor")
    }
    result["loss_by_availability"] = dict(
        available=count(x["rel"]["joint"] for x in winners),
        unavailable=count(x["rel"]["joint"] for x in data if not x["w"]),
    )
    assert (
        result["constant"][2]["read_tail"]
        == result["paired"]["fixed_anchor"]["control_vs_original"]
    )
    assert (
        result["certificate"][-1]["deployed_prefix"]
        == result["paired"]["old"]["joint_vs_control"]
    )
    return result


if __name__ == "__main__":
    payload = run()
    target = Path(__file__).with_suffix(".json")
    blob = json.dumps(payload, sort_keys=True, indent=2) + "\n"
    if not target.exists():
        target.write_bytes(blob.encode())
    assert archive.load(target) == json.loads(blob)
    print(
        "PARTITION46",
        payload["matched"],
        [len(r["menu"]) for r in payload["certificate"]],
    )
