"""Diagnose an old policy's late physical forks using only public branch47 receipts.
The trigger and the 50 branches are frozen. No task, model or hidden test is loaded.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
from pathlib import Path
import json
from . import retest47 as archive

# Prefix predictions are evaluated only at forks reached by the old first gate.
# 279..320 hold three separately reranked probes against the query-49 ledger.
BLOCKS = {
    "past49": range(93),
    "only50": range(279, 293),
    "only51": range(293, 307),
    "only52": range(307, 321),
    "through51": range(279, 307),
    "responses": range(279, 321),
    "state52": range(93, 186),
    "delta52": range(186, 279),
    "all": range(321),
}
FOLDS = ("unit", "domain", "batch", "design")


def records(table, arm, mode):
    out = []
    for (t, k), rows in table.items():
        if k[-1] != mode:
            continue
        for r in rows:
            z = r[arm]
            if "2" not in z["sig"]:
                continue
            x = z["sig"]["2"]
            early = bool(x[17] and x[30] > 26)
            assert ("1" in z["sig"]) == bool(x[17])
            w = int(z["win"], 16)
            a, b = x[295], x[307]
            y = archive.duel(w, 2, 0)
            chosen = z["id"]["built"]
            assert chosen == (1 if early else 2 if a * b > 7 else 0)
            out.append(
                dict(
                    id=(t, k, r["i"], r["j"]),
                    target=(t, k[0], r["i"], r["j"]),
                    unit=(t, k[0], r["i"]),
                    domain=t,
                    batch=k[0],
                    design=k[2],
                    law=x[0],
                    x=x,
                    early=early,
                    selected=chosen == 2,
                    a=a,
                    b=b,
                    y=y,
                    late_vs_early=archive.duel(w, 2, 1),
                )
            )
    return out


def certificate(r):
    # k denotes the rank of C in the old trial list including C. j is the
    # rank of the last old item. The denominator-free comparison inserts a
    # single new value into this fixed list each time.
    x = r["x"]
    h, k = x[1], -x[2]
    j = x[7] + k
    assert 0 < k <= h and 0 <= j <= h
    al, ah = -j - 1, h + 1 - j
    bl, bh = -k - 1, h + 1 - k
    assert al <= r["a"] <= ah and bl <= r["b"] <= bh
    if max(al * bl, ah * bh) <= 7:
        return 49
    if max(r["a"] * bl, r["a"] * bh) <= 7:
        return 51
    return 52


def tally(rows):
    return archive.count(r["y"] for r in rows)


def decisions(rows, flags):
    chosen = [r for r, f in zip(rows, flags, strict=True) if f]
    return dict(
        selected=tally(chosen),
        declined=tally(r for r, f in zip(rows, flags) if not f),
        vs_deployed=archive.count(
            (int(f) - int(r["selected"])) * r["y"] for r, f in zip(rows, flags)
        ),
    )


def panel(rows):
    arrived = [r for r in rows if not r["early"]]
    bypassed = [r for r in rows if r["early"]]
    windows = {}
    for t in (49, 51, 52):
        part = [r for r in arrived if certificate(r) == t]
        assert t == 52 or not any(r["selected"] for r in part)
        windows[str(t)] = decisions(part, [r["selected"] for r in part])
    return dict(
        ready=len(arrived),
        all_late=tally(arrived),
        actual=decisions(arrived, [r["selected"] for r in arrived]),
        diverted_vs_read=tally(bypassed),
        diverted_vs_early=archive.count(r["late_vs_early"] for r in bypassed),
        windows=windows,
        old_split={
            str(i): tally(r for r in arrived if r["x"][17] == i) for i in (0, 1)
        },
        batches={
            str(i): decisions(part, [r["selected"] for r in part])
            for i in (0, 1)
            for part in [[r for r in arrived if r["batch"] == str(i)]]
        },
    )


def contradictory(rows):
    active = [r for r in rows if r["y"]]

    def errors(key):
        cells = defaultdict(Counter)
        for r in rows:
            cells[key(r)][r["y"]] += 1
        return dict(
            total=len(cells),
            labelled=sum(bool(c[1] + c[-1]) for c in cells.values()),
            unavoidable=sum(min(c[1], c[-1]) for c in cells.values()),
        )

    keys = {
        "none": lambda r: 0,
        "threshold": lambda r: r["a"] * r["b"] > 7,
        "product": lambda r: r["a"] * r["b"],
        "pair": lambda r: (r["a"], r["b"]),
        "first_response": lambda r: tuple(r["x"][279:293]),
        "last_two": lambda r: tuple(r["x"][293:]),
        "all_responses": lambda r: tuple(r["x"][279:]),
        "state": lambda r: tuple(r["x"][93:186]),
    }
    cases = []
    for left, right in combinations(active, 2):
        if left["y"] == right["y"] or keys["pair"](left) != keys["pair"](right):
            continue
        x, y = left["x"], right["x"]
        differing = lambda i, n: [j for j in range(i, i + n) if x[j] != y[j]]
        cases.append(
            dict(
                ids=[left["id"], right["id"]],
                outcomes=[left["y"], right["y"]],
                pair=keys["pair"](left),
                past=differing(0, 93),
                responses=[differing(j, 14) for j in (279, 293, 307)],
            )
        )
    return dict(
        keys={k: errors(f) for k, f in keys.items()},
        cases=cases,
        units=len({r["unit"] for r in rows}),
        targets=len({r["target"] for r in rows}),
        labelled_units=len({r["unit"] for r in active}),
    )


def flags(rows, rule):
    if not rule:
        return [False] * len(rows)
    if rule == [1]:
        return [True] * len(rows)
    j, t, greater = rule
    return [(r["x"][j] > t) == greater for r in rows]


def learn(train, columns, label="utility"):
    # Strictly training-only thresholds. Rank by worst net after removing any
    # one represented domain, total net, fewer activations, then first rule.
    pos = sum(1 << i for i, r in enumerate(train) if r["y"] > 0)
    neg = sum(1 << i for i, r in enumerate(train) if r["y"] < 0)
    all_ids = (1 << len(train)) - 1
    ds = defaultdict(int)
    for i, r in enumerate(train):
        ds[r["domain"]] |= 1 << i

    target = {"win": pos, "loss": neg, "change": pos | neg, "utility": None}[label]

    def value(m):
        return (pos & m).bit_count() - (neg & m).bit_count()

    best = (0, 0, 0)
    rule = []
    seen = {0, all_ids}
    if target is None:
        net = value(all_ids)
        constant = net - max([0] + [value(p) for p in ds.values()]), net, -len(train)
        if constant > best:
            best, rule = constant, [1]
    for j in columns:
        buckets = defaultdict(int)
        for i, r in enumerate(train):
            buckets[r["x"][j]] |= 1 << i
        lower = 0
        for t in sorted(buckets):
            lower |= buckets[t]
            for greater, m in [(False, lower), (True, all_ids ^ lower)]:
                if m in seen:
                    continue
                seen.add(m)
                if target is None:
                    v = value(m)
                    if v < best[0]:
                        continue
                    worst = v - max([0] + [value(m & p) for p in ds.values()])
                    key = worst, v, -m.bit_count()
                else:
                    # True-positive rate minus false-positive rate, scaled by
                    # the constant n_positive * n_negative within this fold.
                    gap = (m & target).bit_count() * len(
                        train
                    ) - m.bit_count() * target.bit_count()
                    key = gap, 0, -m.bit_count()
                if key > best:
                    best, rule = key, [j, t, greater]
    return rule


def validate(rows, columns, label="utility"):
    full = learn(rows, columns, label)
    held = {}
    for name in FOLDS:
        rules = {
            u: learn([r for r in rows if r[name] != u], columns, label)
            for u in sorted(set(r[name] for r in rows))
        }
        picks = [flags([r], rules[r[name]])[0] for r in rows]
        held[name] = dict(
            decisions(rows, picks), distinct=len(set(tuple(t) for t in rules.values()))
        )
    return dict(rule=full, fit=decisions(rows, flags(rows, full)), held=held)


def substitute(rows):
    # At the fork, replay any ordered pair drawn from already paid feedback.
    out = {}
    for i, j in product(range(3), repeat=2):
        sel = [r["x"][281 + 14 * i] * r["x"][279 + 14 * j] > 7 for r in rows]
        out[f"{50+i}_{50+j}"] = decisions(rows, sel)
    return out


def randomization(rows, keys):
    # Keep every tie in place. Permute the winner labels strictly within
    # strata of non-ties. Each permutation repeats the best threshold search.
    active = [r for r in rows if r["y"]]
    blocks = defaultdict(list)
    for i, r in enumerate(active):
        blocks[tuple(r[k] for k in keys)].append(i)
    choices = []
    for ids in blocks.values():
        nw = sum(active[i]["y"] > 0 for i in ids)
        choices.append([sum(1 << i for i in perm) for perm in combinations(ids, nw)])
    permutations = [sum(m) for m in product(*choices)]
    truth = sum(1 << i for i, r in enumerate(active) if r["y"] > 0)
    assert truth in permutations and len(set(permutations)) == len(permutations)
    univ = (1 << len(active)) - 1
    masks = []
    for j in range(321):
        q = {0, univ}
        for u in {r["x"][j] for r in active}:
            t = sum(1 << i for i, r in enumerate(active) if r["x"][j] <= u)
            q.update((t, univ ^ t))
        masks.append(q)

    def assess(candidates):
        # This diagnostic maximizes gross net, not the deployment learner's
        # lexicographic objective. The null repeats this same maximization.
        def best(w):
            return max(2 * (w & m).bit_count() - m.bit_count() for m in candidates)

        result = best(truth)
        vals = Counter(best(w) for w in permutations)
        tail = Fraction(
            sum(v for score, v in vals.items() if score >= result), len(permutations)
        )
        return dict(observed=result, tail=str(tail), patterns=len(candidates))

    summary = {
        name: assess(set().union(*(masks[j] for j in columns)))
        for name, columns in BLOCKS.items()
    }
    selected = sum(1 << i for i, r in enumerate(active) if r["selected"])
    summary["original"] = assess({selected})
    return dict(trials=len(permutations), results=summary)


def run():
    assert archive.run() == archive.load(archive.ROOT / "retest47.json")
    table, _ = archive.unpack()
    panels = {arm + m: records(table, arm, m) for arm, m in product(archive.ARMS, "01")}
    base = panels["main0"]
    rows = [r for r in base if not r["early"]]
    assert len(base) == 60 and len(rows) == 50 and tally(rows) == [10, 9, 31]
    assert tally(r for r in rows if r["selected"]) == [3, 3, 4]
    models = {k: validate(rows, fields) for k, fields in BLOCKS.items()}
    for t in (50, 51, 52):
        for name in ("change", "win", "loss"):
            models[f"{name}{t}"] = validate(rows, range(279, 279 + 14 * (t - 49)), name)
    assert len(models) == len(BLOCKS) + 9
    results = {}
    for key, part in panels.items():
        pool = [r for r in part if not r["early"]]
        rules = {
            name: decisions(pool, flags(pool, spec["rule"]))
            for name, spec in models.items()
        }
        results[key] = dict(panel(part), reuse=rules, original_timing=substitute(pool))
    return dict(
        summary=results,
        conflicts=contradictory(rows),
        models=models,
        permute_domain=randomization(rows, ["domain"]),
        permute_design=randomization(rows, ["batch", "design", "law"]),
    )


if __name__ == "__main__":
    obj = run()
    target = Path(__file__).with_suffix(".json")
    blob = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    if not target.exists():
        target.write_bytes(blob.encode())
    assert json.loads(blob) == archive.load(target)
    print(
        "IDENTIFY48",
        obj["summary"]["main0"]["actual"],
        obj["summary"]["main0"]["windows"],
    )
