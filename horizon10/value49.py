"""Single-pivot paratopy search and exact row-query experiments for order 10."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys
from math import factorial, prod

from combinatorics.transversal import analyze, transversals
from incidence.corners import BORDERS, ID, fit_order, inverse, joint, parts, relative
from .one48 import ROOT, SEEDS, swaps

AXES = tuple(permutations(range(3)))
H = factorial(9)


def inputs():
    one = json.loads((ROOT / "one48.json").read_bytes())
    old = json.loads((ROOT.parent / "incidence/corners.json").read_bytes())
    d = {q: label for label, _, q in SEEDS}
    for j, v in enumerate(one["vertices"]):
        d.setdefault(v["square"], "N" + str(j))
    for v in old["wedges"]:
        d.setdefault(v["digits"][0], "P" + str(v["center"]))
    d.setdefault(json.loads((ROOT / "border48.json").read_bytes())["before"], "U")
    for label, _, q in SEEDS:
        for i, w in enumerate(sorted(set(swaps(q, True)) - {q})):
            d.setdefault(w, f"{label}.{i}")
    return d


def maps(q):
    """Renumber the 100 points by an ordered pair of axes from the pivot."""
    for i, j, k in AXES:
        p = [None] * 100
        s = [None] * 100
        for n, x in enumerate(q):
            z = (n // 10, n % 10, x)
            m = 10 * z[i] + z[j]
            s[m], p[m] = z[k], n
        yield tuple(s), p


def cycles(p):
    left = set(ID)
    out = []
    while left:
        i = left.pop()
        v = [i]
        while p[v[-1]] != i:
            v.append(p[v[-1]])
            left.remove(v[-1])
        out.append(tuple(v))
    return out


def labelings(cs):
    by_size = defaultdict(list)
    for c in cs:
        by_size[len(c)].append(c)
    for batches in product(*(permutations(by_size[k]) for k in sorted(by_size))):
        seq = [v for batch in batches for v in batch]
        for offset in product(*(range(len(c)) for c in seq)):
            yield sum((c[k:] + c[:k] for c, k in zip(seq, offset)), ())


def canonical(q):
    # A marked ordered row pair fixes the column permutation up to its centralizer.
    choices = defaultdict(list)
    for s, _ in maps(q):
        rows = [s[10 * r : 10 * r + 10] for r in ID]
        for a, b in permutations(rows, 2):
            cs = cycles(relative(a, b))
            key = tuple(sorted(map(len, cs)))
            choices[key].append((rows, a, cs))

    def size(key):
        return prod(key) * prod(map(factorial, Counter(key).values()))

    key = min(choices, key=lambda k: (size(k) * len(choices[k]), k))
    best, hits = None, 0
    for rows, a, cs in choices[key]:
        for h in labelings(cs):
            rev = inverse(tuple(a[j] for j in h))
            y = [None] * 10
            for row in rows:
                y[rev[row[h[0]]]] = tuple(rev[row[j]] for j in h)
            t = sum(y, ())
            if best is None or t < best:
                best, hits = t, 0
            if t == best:
                hits += 1
    return best, hits


def classes():
    groups = defaultdict(list)
    for q, name in inputs().items():
        groups[canonical(tuple(map(int, q)))].append(name)
    assert len(groups) == len({q for q, _ in groups})
    return groups


def score(a, b):
    return len(set(zip(a, b)))


def digits(q):
    return "".join(map(str, q))


def packing(ls, k=0, used=0):
    if k == len(ls):
        return 0
    skip = packing(ls, k + 1, used)
    if used & ls[k]:
        return skip
    return max(skip, 1 + packing(ls, k + 1, used | ls[k]))


def near(s, w):
    """Every cell set with ten distinct rows and columns and total deficit <= 1."""
    S = [1 << x for x in s]
    W = [1 << x for x in w]
    ans = []

    def visit(i, cols, l, r, bonus, m):
        if i == 100:
            ans.append((m, bonus))
            return
        full = cols
        while cols:
            b = cols & -cols
            j = i + b.bit_length() - 1
            cols -= b
            k = bonus - bool(l & S[j]) - bool(r & W[j])
            if k > 0:
                visit(i + 10, full ^ b, l | S[j], r | W[j], k, m | 1 << j)

    visit(0, 1023, 0, 0, 2, 0)
    return ans


def weighted(ls, k=0, used=0):
    if k == len(ls):
        return 0
    m, w = ls[k]
    skip = weighted(ls, k + 1, used)
    if m & used:
        return skip
    return max(skip, w + weighted(ls, k + 1, used | m))


def holdings(q, mates):
    """One edge is fixed. Which edges merit the cost of testing all border labels?"""
    hist = Counter()
    hard = {}
    if mates:
        ls = list(transversals(q))
        indices = [[i for i in range(100) if line >> i & 1] for line in ls]
        for j, w in enumerate(mates):
            good = [
                u for cells, u in zip(indices, ls) if len({w[i] for i in cells}) == 10
            ]
            m = packing(good)
            hist[(len(good), m)] += 1
            if m >= 1:
                hard[j] = good
    return {f"{n},{k}": v for (n, k), v in sorted(hist.items())}, hard


def filtered(lines, mp, f, r, c):
    """For each anchoring of this edge, restrict its two cheapest levels to role v."""
    rule = [(line.index(c), f.index(line[r]), b) for line, b in lines]
    masks = [sum(1 << (10 * i + j) for i, j in enumerate(line)) for line, b in lines]
    out = Counter()
    for t, u, v in permutations(range(3)):
        x, y = relative(BORDERS[t], BORDERS[u]), relative(BORDERS[t], BORDERS[v])
        # Duplicating the same constraint enumerates all 40 single conjugators.
        for h in joint(mp, mp, x, x):
            chosen = [
                (m, b) for m, (i, j, b) in zip(masks, rule) if h[y[h.index(i)]] == j
            ]
            out[weighted(chosen)] += 1
    assert sum(out.values()) == 240
    return out


def classify(f, ws, r, c):
    """Classify mates by relative column permutation in the pivot's row coordinates."""
    out = defaultdict(list)
    # column map f(row) is the column carrying the corner-column symbol in row r.
    rev = inverse(f)
    for j, w in enumerate(ws):
        row = w[10 * r : 10 * r + 10]
        mp = tuple(rev[row.index(x)] for x in w[c::10])
        if parts(mp):
            out[mp].append(j)
    return out


def query_curve(d):
    """Distinct compatible permutations, not duplicate mate names, are actions."""
    n = len(d)
    small = Counter()
    large = Counter()
    for p in d:
        low = set(sum(parts(p)[1:3], []))
        high = set(parts(p)[3])
        assert not (low & high) and len(low) == 4 and len(high) == 5
        small.update(low)
        large.update(high)
    curve = []
    for k in range(n + 1):

        def count(w, mult):
            return w * sum(min(k, m) for m in mult.values())

        curve.append((40 * k, count(10, small), count(8, large)))
    assert curve[-1] == (40 * n,) * 3
    assert all(
        2 * y[j] >= x[j] + z[j]
        for x, y, z in zip(curve, curve[1:], curve[2:])
        for j in (1, 2)
    )
    return tuple(curve)


def study(q, profile, mates):
    unrestricted = Counter(score(a, b) for a, b in combinations(mates, 2))
    assert unrestricted[100] == profile["compatible"]
    hist = Counter()
    capacity = Counter()
    actions = Counter()
    joint_sizes = Counter()
    joint_scores = Counter()
    common, hard = holdings(q, mates)
    screened = Counter()
    by_axes = {}
    exemplars = {}
    best = None
    for axes, (s, order) in zip(AXES, maps(q)):
        ws = [tuple(w[i] for i in order) for w in mates]
        # Exchanging a symbol with a row changes which lines may incur one loss.
        # Only transposing row and column preserves both cost levels.
        if axes[2] not in by_axes:
            known = {}
            for j, marks in hard.items():
                found = near(s, ws[j])
                raw = [
                    (sum(1 << order[i] for i in range(100) if m >> i & 1), b)
                    for m, b in found
                ]
                assert {m for m, b in raw if b == 2} == set(marks)
                known[j] = raw
            by_axes[axes[2]] = known
        hard_lines = {
            j: [
                (tuple(k % 10 for k, z in enumerate(order) if m >> z & 1), b)
                for m, b in lines
            ]
            for j, lines in by_axes[axes[2]].items()
        }
        for r, c in product(ID, repeat=2):
            f = relative(s[10 * r : 10 * r + 10], s[c::10])
            d = classify(f, ws, r, c)
            hist[len(d)] += 1
            actions[sum(map(len, d.values())), len(d)] += 1
            if not d:
                continue
            if hard_lines:
                for mp, candidates in d.items():
                    for j in candidates:
                        if j in hard_lines:
                            screened.update(filtered(hard_lines[j], mp, f, r, c))
            curve = query_curve(d)
            capacity[curve] += 1
            # Not every pair of admissible permutations shares a conjugator.
            by_support = defaultdict(list)
            for p in d:
                by_support[tuple(sorted(parts(p)[3]))].append(p)
            for t in range(3):
                u, v = sorted({0, 1, 2} - {t})
                x, y = (
                    relative(BORDERS[t], BORDERS[u]),
                    relative(BORDERS[t], BORDERS[v]),
                )
                for part in by_support.values():
                    for pa, pb in permutations(part, 2):
                        maps_ab = list(joint(pa, pb, x, y))
                        if not maps_ab:
                            continue
                        assert len(maps_ab) == 4
                        pairs = [
                            (score(ws[i], ws[j]), i, j)
                            for i, j in product(d[pa], d[pb])
                        ]
                        value, i, j = max(pairs)
                        joint_sizes[len(pairs)] += len(maps_ab)
                        joint_scores[value] += len(maps_ab)
                        if best is None or best["score"] < value:
                            h = maps_ab[0]
                            triple = fit_order(
                                [s, ws[i], ws[j]], (r, c), (t, u, v), False, h
                            )
                            assert (
                                score(triple[t], triple[u])
                                == score(triple[t], triple[v])
                                == 100
                            )
                            assert value == score(triple[u], triple[v])
                            best = dict(
                                score=value,
                                axes=digits(axes),
                                corner=[r, c],
                                pivot=t,
                                rows=digits(h),
                                digits=[digits(z) for z in triple],
                            )
            # Record orientations where paying one query beats a fresh attempt.
            for k in range(1, len(d)):
                _, a, b = curve[k]
                _, prev_a, prev_b = curve[k - 1]
                options = []
                if max(a, b) > 40 * (k + 1):
                    options.append("pays")
                if (a - b) * (prev_a - prev_b) < 0:
                    options.append("reversal")
                if max(a, b) - 40 * k > max(curve[1][1:]) - 40:
                    options.append("later")
                if a == b == 40 * k and len(d) > 1:
                    options.append("blind")
                for tag in options:
                    if tag not in exemplars:
                        exemplars[tag] = dict(
                            axes=digits(axes),
                            corner=[r, c],
                            k=k,
                            frequencies={digits(p): len(a) for p, a in d.items()},
                            curve=[list(row) for row in curve],
                        )
    assert sum(hist.values()) == 600
    return (
        dict(
            lines=profile["lines"],
            mates=len(mates),
            unrestricted={str(k): v for k, v in sorted(unrestricted.items())},
            common=common,
            screened={str(k): v for k, v in sorted(screened.items())},
            hist={str(k): v for k, v in sorted(hist.items())},
            actions={f"{a},{b}": v for (a, b), v in sorted(actions.items())},
            joint_sizes={str(k): v for k, v in sorted(joint_sizes.items())},
            joint_scores={str(k): v for k, v in sorted(joint_scores.items())},
            best=best,
        ),
        capacity,
        exemplars,
    )


def direct(witness):
    """Check two single-query columns against every hidden permutation by brute force."""
    classes = {tuple(map(int, p)) for p in witness["frequencies"]}
    r = witness["corner"][0]
    x = relative(BORDERS[0], BORDERS[1])
    wins = Counter()
    tr = {1: defaultdict(Counter), 5: defaultdict(Counter)}
    for z in permutations([i for i in ID if i != r]):
        h = (r,) + z
        p = [0] * 10
        for i in ID:
            p[h[i]] = h[x[i]]
        p = tuple(p)
        if p in classes:
            wins[p] += 1
            for j in tr:
                tr[j][h[j]][p] += 1
    assert set(wins) == classes
    for k, row in enumerate(witness["curve"]):
        best = lambda c: sum(n for _, n in c.most_common(k))
        assert [best(wins)] + [
            sum(best(c) for c in a.values()) for a in tr.values()
        ] == row


def summary(data, capacities, examples):
    by_slots = Counter()
    weight = Counter()
    hist = Counter()
    caps = Counter()
    unrestricted = Counter()
    for a in data:
        g = a["symmetry"]
        eligible = sum(int(k) * v for k, v in a["hist"].items()) * 3 * 2 * 40
        both = sum(a["joint_scores"].values())
        n = 600 * 3 * H
        values = [n - eligible + both, eligible - 2 * both, both]
        assert all(v >= 0 and v % g == 0 for v in values)
        for j, k in enumerate(["zero", "one", "both"]):
            by_slots[k] += values[j] // g
        for k, v in a["joint_scores"].items():
            assert v % g == 0
            hist[k] += v // g
        caps.update(a["screened"])
        unrestricted.update(a["common"])
    for curve, count in capacities.items():
        n = len(curve) - 1
        if n < 2:
            continue
        weight["multi"] += count
        has_gain = any(max(a, b) > c for c, a, b in curve)
        pays = any(max(a, b) > c + 40 for c, a, b in curve[:-1])
        flips = any(a > b for _, a, b in curve) and any(a < b for _, a, b in curve)
        later = max(max(a, b) - c for c, a, b in curve) > max(curve[1][1:]) - 40
        for k, condition in [
            ("gain", has_gain),
            ("pays", pays),
            ("flip", flips),
            ("later", later),
        ]:
            if condition:
                weight[k] += count
    for example in examples.values():
        direct(example)
    return dict(
        centers=dict(by_slots),
        distinct=sum(by_slots.values()),
        joint=dict(hist),
        screened=dict(caps),
        common=dict(unrestricted),
        queries=dict(weight),
        examples=examples,
        classes=len(data),
        sources=len(inputs()),
        mates=sum(a["mates"] for a in data),
        peak=max(int(k) for a in data for k in a["unrestricted"]),
    )


def run(items):
    rows = []
    examples = {}
    capacities = Counter()
    for j, (q, g, names, profile, mates) in enumerate(items):
        result, cap, ex = study(q, profile, mates)
        result.update(pivot=digits(q), symmetry=g, sources=names)
        rows.append(result)
        capacities.update(cap)
        for typ, data in ex.items():
            examples.setdefault(typ, dict(index=j, **data))
        if j % 50 == 0 or result["best"]:
            print(j, names[0], result["mates"], result["joint_scores"], flush=True)
        if profile["compatible"]:
            raise RuntimeError("Compatible unrestricted resolutions", names, result)
    return dict(summary=summary(rows, capacities, examples), rows=rows)


def generate():
    for (q, g), names in classes().items():
        p, m = analyze(q)
        yield q, g, names, p, m


def save(out):
    path = ROOT / "value49.json"
    print(out["summary"]["centers"], out["summary"]["joint"], out["summary"]["queries"])
    if path.exists():
        assert out == json.loads(path.read_bytes())
    else:
        path.write_bytes((json.dumps(out, sort_keys=True, indent=1) + "\n").encode())


def check_positive(out):
    """Rebuild every positive pivot and deduplicate by its full 100 digits."""
    explicit = {}
    for a in out["rows"]:
        if not a["joint_scores"]:
            continue
        q = tuple(map(int, a["pivot"]))
        _, mates = analyze(q)
        group = Counter()
        for s, order in maps(q):
            ws = [tuple(w[i] for i in order) for w in mates]
            for r, c in product(ID, repeat=2):
                f = relative(s[10 * r : 10 * r + 10], s[c::10])
                d = classify(f, ws, r, c)
                for t in range(3):
                    u, v = sorted({0, 1, 2} - {t})
                    x, y = (
                        relative(BORDERS[t], BORDERS[u]),
                        relative(BORDERS[t], BORDERS[v]),
                    )
                    for p, L in d.items():
                        for h in joint(p, p, x, x):
                            b = tuple(h[y[h.index(i)]] for i in ID)
                            if b not in d:
                                continue
                            val, i, j = max(
                                (score(ws[i], ws[j]), i, j) for i, j in product(L, d[b])
                            )
                            triple = fit_order(
                                [s, ws[i], ws[j]], (r, c), (t, u, v), False, h
                            )
                            assert (
                                score(triple[t], triple[u])
                                == score(triple[t], triple[v])
                                == 100
                            )
                            assert score(triple[u], triple[v]) == val
                            key = t, triple[t]
                            assert explicit.setdefault(key, val) == val
                            group[key] += 1
        assert set(group.values()) == {a["symmetry"]}
    z = out["summary"]
    assert Counter(map(str, explicit.values())) == z["joint"]
    assert len(explicit) == z["centers"]["both"]
    assert max(map(int, z["screened"])) <= 10
    for example in z["examples"].values():
        direct(example)
    print(
        "Explicit double-edge centers",
        len(explicit),
        "query witnesses",
        len(z["examples"]),
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        check_positive(json.loads((ROOT / "value49.json").read_bytes()))
    else:
        save(run(generate()))
