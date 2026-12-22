"""Old v46b timing receipts. Exact finite separation plus grouped out-of-sample attacks.
No task imports, numerical dependencies, controller changes or target queries.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
from math import comb
from pathlib import Path
from functools import lru_cache
import json
from . import retest46 as b

COLS = range(93)
PAIRS = list(combinations(COLS, 2))


def records(table, arm, mode):
    out = []
    for (tag, key), rs in table.items():
        if key[-1] != mode:
            continue
        for r in rs:
            q = r[arm]
            x = tuple(q["root"])
            if not x:
                continue
            y = b.timing(q)
            early, late = (q["relative"][s] for s in (b.EARLY, b.LATE))
            assert (q["leaf"][b.EARLY] == 0) == (x[17] == 0)
            assert (early - late) * y >= 0 and (y or early == late)
            out.append(
                dict(
                    id=(tag, key, r["i"], r["j"]),
                    unit=(tag, key[0], r["i"]),
                    target=(tag, key[0], r["i"], r["j"]),
                    domain=tag,
                    batch=key[0],
                    design=key[2],
                    x=x,
                    bit=int(x[39] > 16),
                    y=y,
                    early=early,
                    late=late,
                    same=q["leaf"][b.EARLY] == q["leaf"][b.LATE],
                )
            )
    return out


def changed(R):
    return [r for r in R if r["y"]]


def errors(labels):
    return sum(min(t[0], t[1]) for t in labels.values())


def counts(rows, key):
    out = defaultdict(lambda: [0, 0])
    for r in rows:
        out[key(r)][int(r["y"] > 0)] += 1
    return out


def tally(rows, decisions):
    # decisions are +1 for early and -1 for late. The deployed comparison
    # comes directly from the matched early/late pair, not from signs vs v43.
    assert len(rows) == len(decisions)
    return dict(
        eligible=len(rows),
        early=decisions.count(1),
        vs_other_timing=b.count(r["y"] * a for r, a in zip(rows, decisions)),
        vs_deployed=b.count(
            r["y"] * a if a != 2 * r["bit"] - 1 else 0 for r, a in zip(rows, decisions)
        ),
        vs_v43=b.count(
            r["early"] if a > 0 else r["late"] for r, a in zip(rows, decisions)
        ),
    )


def cut_search(rows, use_bit=True):
    # Conflicts are oppositely labelled pairs indistinguishable at the start.
    pairs = [
        (r, s)
        for r, s in combinations(rows, 2)
        if (not use_bit or r["bit"] == s["bit"]) and r["y"] != s["y"]
    ]
    cols = {}
    for j in COLS:
        for threshold in sorted({r["x"][j] for r in rows})[:-1]:
            x = sum(
                1 << k
                for k, (r, s) in enumerate(pairs)
                if (r["x"][j] > threshold) != (s["x"][j] > threshold)
            )
            if x:
                cols.setdefault(x, (j, threshold))
    # A dominated cut cannot improve cardinality when any column can be reused.
    keys = []
    for m in sorted(cols, key=int.bit_count, reverse=True):
        if not any(m & u == m for u in keys):
            keys.append(m)
    options = [
        sum(1 << j for j, m in enumerate(keys) if m >> i & 1) for i in range(len(pairs))
    ]
    by = sorted(range(len(pairs)), key=lambda i: options[i].bit_count())

    def solve(left, choices, k):
        nonlocal calls
        calls += 1
        if not left:
            return []
        if k == 1:
            for j in by:
                if left >> j & 1:
                    choices &= options[j]
                    if not choices:
                        return
            return [(choices & -choices).bit_length() - 1]
        j = next(i for i in by if left >> i & 1)
        take = choices & options[j]
        while take:
            low = take & -take
            i = low.bit_length() - 1
            choices ^= low
            take ^= low
            a = solve(left & ~keys[i], choices, k - 1)
            if a is not None:
                return [i] + a

    visits = []
    for h in range(1, len(keys) + 2):
        calls = 0
        z = solve((1 << len(pairs)) - 1, (1 << len(keys)) - 1, h)
        visits.append(calls)
        if z is not None:
            tests = [cols[keys[j]] for j in z]
            assert all(
                any((r["x"][j] > u) != (s["x"][j] > u) for j, u in tests)
                for r, s in pairs
            )
            return dict(
                conflicts=len(pairs),
                distinct=len(cols),
                retained=len(keys),
                visits=visits,
                tests=tests,
            )
    raise ValueError("not separable")


def null_count(cells, need):
    # Number of labelings with 'need' positives constant within each cell.
    coeff = [1] + [0] * need
    for n in cells:
        for i in range(need, n - 1, -1):
            coeff[i] += coeff[i - n]
    return coeff[-1]


def raw_audit(W):
    good = Counter()
    partitions = set()
    expected = 0
    num = [sum(r["bit"] == b for r in W) for b in range(2)]
    need = [sum(r["bit"] == b and r["y"] > 0 for r in W) for b in range(2)]
    den = comb(num[0], need[0]) * comb(num[1], need[1])
    for i, j in PAIRS:
        cells = [defaultdict(list), defaultdict(list)]
        for k, r in enumerate(W):
            cells[r["bit"]][(r["x"][i], r["x"][j])].append(k)
        expected += null_count(
            [len(c) for c in cells[0].values()], need[0]
        ) * null_count([len(c) for c in cells[1].values()], need[1])
        sets = tuple(sorted(tuple(c) for u in cells for c in u.values()))
        if all(len({W[k]["y"] for k in c}) == 1 for c in sets):
            good[str(len(sets))] += 1
            partitions.add(sets)
    return dict(
        perfect=sum(good.values()),
        distinct=len(partitions),
        cell_counts=dict(good),
        expected=str(Fraction(expected, den)),
    )


def key(r, cols, cuts):
    return (r["bit"], *(r["x"][j] for j in cols), *(r["x"][j] > u for j, u in cuts))


def fit(train):
    # Terminal ties contribute the same to either timing. Drop only for fitting.
    # Empirical errors, then fewer cells, then feature index / threshold order.
    def best(candidates):
        def score(pair):
            bins = counts(train, lambda r: key(r, *pair))
            return errors(bins), len(bins), pair

        return min(candidates, key=score)

    axes = [(j, sorted({r["x"][j] for r in train})[:-1]) for j in COLS]
    specs = dict(
        old_bit=((), ()),
        one_test=best(((), ((j, u),)) for j, vals in axes for u in vals),
        one_value=best(((j,), ()) for j in COLS),
        two_values=best((ij, ()) for ij in PAIRS),
        min_tests=((), tuple(cut_search(train)["tests"])),
    )
    out = {}
    for name, spec in specs.items():
        labels = counts(train, lambda r: key(r, *spec))
        out[name] = dict(spec=spec, labels=labels)
    return out


def predict(model, r):
    q = model["labels"].get(key(r, *model["spec"]))
    return (1 if q and q[1] > q[0] else -1), not q


def test(R, lookup):
    results = {}
    for name in lookup(R[0]):
        actions = []
        novel = []
        read = []
        for r in R:
            a, miss = predict(lookup(r)[name], r)
            actions.append(a)
            if miss:
                novel.append(r["y"])
            read.append(0 if miss else r["early"] if a > 0 else r["late"])
        row = tally(R, actions)
        first, last, tied = b.count(novel)
        results[name] = dict(
            row,
            unseen_decisive=first + last,
            unseen=[first, last, tied],
            errors_if_unseen_early=row["vs_other_timing"][1] - first + last,
            read_if_unseen_vs_v43=b.count(read),
        )
    return results


def crossfit(R):
    W = changed(R)

    @lru_cache(None)
    def fitted(kept):
        return fit([W[i] for i in kept])

    full = fitted(tuple(range(len(W))))
    data = dict(in_sample=test(R, lambda _: full))
    for group in ("unit", "domain", "batch", "design"):
        models = {
            s: fitted(tuple(i for i, w in enumerate(W) if w[group] != s))
            for s in sorted({r[group] for r in R})
        }
        data[group] = test(R, lambda r: models[r[group]])
    return full, data


def exposure(R):
    # Maximize absolute separation between decisive and tied outcomes.
    # Compare integer numerators, hence no rounding-dependent test selection.
    active = sum(r["y"] != 0 for r in R)
    tied = len(R) - active

    def candidate(j, u):
        a = sum(r["x"][j] > u and r["y"] != 0 for r in R)
        b = sum(r["x"][j] > u and r["y"] == 0 for r in R)
        return -abs(a * tied - b * active), j, u, a, b

    _, j, u, a, z = min(
        candidate(j, t) for j in COLS for t in sorted({r["x"][j] for r in R})[:-1]
    )
    return dict(test=[j, u], above=[a, z], below=[active - a, tied - z])


def diagnosis(R):
    W = changed(R)

    def detail(part):
        return b.count(q["y"] for q in part)

    def subset(fn):
        return [detail([r for r in R if int(fn(r)) == v]) for v in range(2)]

    return dict(
        eligible=len(R),
        same_path=sum(r["same"] for r in R),
        distinct_tie=sum(not r["same"] and not r["y"] for r in R),
        direct=detail(R),
        old_bit=subset(lambda r: r["bit"]),
        point_change=subset(lambda r: r["x"][17]),
        old_floor=errors(counts(W, lambda r: r["bit"])),
        root_floor=errors(counts(W, lambda r: r["x"])),
        deployed=tally(R, [2 * r["bit"] - 1 for r in R]),
    )


def sample(R):
    W = changed(R)
    same = [(r, s) for r, s in combinations(W, 2) if r["target"] == s["target"]]
    opposite = [(r, s) for r, s in same if r["y"] != s["y"]]

    def example(r, s):
        return dict(
            ids=[r["id"], s["id"]],
            law=[r["x"][0], s["x"][0]],
            score=[r["x"][39], s["x"][39]],
            relative=[[q["early"], q["late"]] for q in (r, s)],
            different=[j for j in COLS if r["x"][j] != s["x"][j]],
        )

    groups = {}
    for keyname in ("domain", "design", "batch"):
        groups[keyname] = {
            k: diagnosis([r for r in R if r[keyname] == k])["old_bit"]
            for k in sorted({x[keyname] for x in R})
        }
    return dict(
        units=len({r["unit"] for r in W}),
        targets=len({r["target"] for r in W}),
        paired=len(same),
        reversal=[example(r, s) for r, s in opposite],
        groups=groups,
        direction_hidden=[r["id"] for r in W if r["early"] == r["late"]],
    )


def run():
    assert b.run() == b.load(b.ROOT / "retest46.json")
    table, _ = b.unpack()
    R = records(table, "main", "0")
    W = changed(R)
    assert len(R) == 359 and len(W) == 43
    full, held = crossfit(R)
    specs = {
        name: dict(spec=m["spec"], cells=len(m["labels"]), errors=errors(m["labels"]))
        for name, m in full.items()
    }
    result = dict(
        train=specs,
        held=held,
        with_bit=cut_search(W),
        without_bit=cut_search(W, False),
        selection=exposure(R),
        sample=sample(R),
        pair_null=raw_audit(W),
        constant_early=tally(R, [1] * len(R)),
        constant_late=tally(R, [-1] * len(R)),
        oracle=tally(R, [1 if r["y"] == 1 else -1 for r in R]),
        panels={},
    )
    for arm, mode in product(b.ARMS, "01"):
        rows = records(table, arm, mode)
        result["panels"][arm + mode] = dict(
            diagnosis(rows), transfer=test(rows, lambda _: full)
        )
    main = result["panels"]["main0"]
    assert main["deployed"]["vs_other_timing"][:2] == [21, 22]
    assert main["old_floor"] == 21
    assert specs["min_tests"]["errors"] == specs["two_values"]["errors"] == 0
    assert main["transfer"] == held["in_sample"]
    return result


if __name__ == "__main__":
    report = run()
    target = Path(__file__).with_suffix(".json")
    content = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if not target.exists():
        target.write_bytes(content.encode())
    assert b.load(target) == json.loads(content)
    print("NEED47", report["train"], report["selection"], report["pair_null"])
