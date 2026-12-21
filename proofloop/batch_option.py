"""Second freeze. Learn the length AND composition of a reversible query plan.
Only the first 5 instances in dimensions 2,5,10 are permitted during fitting."""

from .option.bbob import choices, live
from .option.blind import HOME, seal, policies
from .option.board import read, put, Path, np, sha256, sys, product
from math import log1p
from collections import Counter
import json

DIR = Path(__file__).parent / "batches"
DIMS = (2, 5, 10)


def plans(n):
    # A batch is any nonempty submultiset of the available suffix.
    return [(i, size - i) for size in range(n, 0, -1) for i in range(size + 1)]


def scaled(prefix, score):
    return min(
        1000000,
        round(1000 * (min(prefix) - score) / max(1e-12, max(prefix) - min(prefix))),
    )


def context(prefix, center, arms):
    def radii(pts):
        return sorted(sum((a - b) ** 2 for a, b in zip(p, center)) for p in pts)

    x, y = map(radii, arms)
    cmp = lambda a, b: int(a > b) - int(a < b)
    ordered = sorted(prefix)
    return (
        cmp(sum(x), sum(y)),
        cmp(x[0], y[0]),
        cmp(x[-1], y[-1]),
        cmp(ordered[0] + ordered[-1], 2 * ordered[6]),
        len(center),
    )


def features(c, x, y):
    u = x[-1]
    v = y[-1]
    return (
        *c,
        int(u > 0),
        int(v > 0),
        int(u > v) - int(v > u),
        int(len(x) > 1 and x[-2] < u),
        int(len(y) > 1 and y[-2] < v),
        u.bit_length(),
        v.bit_length(),
    )


def case(f, design, reverse):
    f.reset()
    pre, offsets, far = design
    raw = [f(p) for p in pre]
    center = pre[raw.index(min(raw))]
    near = [[min(5.0, max(-5.0, a + b)) for a, b in zip(center, z)] for z in offsets]
    arms = (far, near) if reverse else (near, far)
    return raw, arms, context(raw, center, arms)


def stream(off, insts, dims):
    import ioh

    for fid, d, ins in product(range(1, 25), dims, insts):
        f = ioh.get_problem(
            fid, instance=ins, dimension=d, problem_class=ioh.ProblemClass.BBOB
        )
        design = choices(d, 2600000 + 10000 * fid + 100 * d + ins, off)
        for rev in (False, True):
            yield f, design, rev, (fid, d, ins)


def retrospective(off):
    for f, design, rev, idx in stream(off, range(1, 6), DIMS):
        raw, arms, c = case(f, design, rev)
        # Development only. Generate every alternative purchase once.
        x, y = [
            np.minimum.accumulate([min(raw)] + [f(p) for p in pts]).tolist()
            for pts in arms
        ]
        if f.state.evaluations != 24:
            raise ValueError("training cost")
        sx, sy = [[scaled(raw, z) for z in row] for row in (x, y)]
        cost = [
            [round(1e6 * log1p(max(0.0, min(v, w) - f.optimum.y))) for w in y]
            for v in x
        ]
        yield idx, rev, c, sx, sy, cost


def key(f, axes):
    h = 0
    for a in axes:
        h = h * 64 + f[a] + 1
    return str(h)


def lookup(rule, i, j, f):
    cell = rule["nodes"][str((i, j))]
    return cell["actions"].get(key(f, rule["axes"]), cell["default"])


def fit(data, axes, terminal=False):
    # Cost is terminal log-error in micro-units. With identical total risk
    # prefer fewer future reviews, then larger batches.
    n = len(data)
    multiplier = 7 * n + 1
    code = {}
    future = {}
    for s in range(6, -1, -1):
        for i in range(s + 1):
            j = s - i
            if s == 6:
                future[i, j] = np.array(
                    [z[-1][i][j] * multiplier for z in data], dtype=np.int64
                )
                continue
            ids = [
                key(features(c, x[: i + 1], y[: j + 1]), axes)
                for _, _, c, x, y, _ in data
            ]
            actions = [
                (a, b) for a, b in plans(6 - s) if not terminal or a + b == 6 - s
            ]
            scores = np.stack([future[i + a, j + b] for a, b in actions])
            default = actions[int(scores.sum(axis=1).argmin())]
            cols, inv = np.unique(ids, return_inverse=True)
            cube = np.zeros((len(actions), len(cols)), dtype=np.int64)
            for a, row in enumerate(scores):
                np.add.at(cube[a], inv, row)
            winner = cube.argmin(axis=0)
            code[str((i, j))] = dict(
                actions={str(h): actions[q] for h, q in zip(cols, winner)},
                default=default,
            )
            future[i, j] = scores[winner[inv], np.arange(n)] + 1
    return dict(axes=list(axes), nodes=code)


def score(rule, data):
    counts = Counter()
    total = steps = 0
    for (_, d, _), rev, c, x, y, cost in data:
        i = j = 0
        while i + j < 6:
            a, b = lookup(rule, i, j, features(c, x[: i + 1], y[: j + 1]))
            steps += 1
            i += a
            j += b
        gap = cost[6 * int(not rev)][6 * int(rev)] - cost[i][j]
        counts[d] += gap
        total += gap
    return [min(counts.values()), total, -steps]


def train():
    DIR.mkdir(exist_ok=True)
    result = {}
    for off in (False, True):
        raw = list(retrospective(off))
        data = [r for r in raw if r[0][2] <= 3]
        valid = [r for r in raw if r[0][2] > 3]
        memo = {}
        winner = ()
        rounds = []
        for i in range(3):
            # Try adding/removing each sensor, including instantaneous geometry.
            for a in [winner] + [
                tuple(sorted(set(winner) ^ {q}))
                for q in range(len(features(data[0][2], [0], [0])))
            ]:
                if a not in memo:
                    memo[a] = score(fit(data, a), valid)
            winner = max(sorted(memo), key=lambda a: memo[a])
            rounds.append(dict(axes=winner, validation=memo[winner], tried=len(memo)))
            print(off, i, rounds[-1], flush=True)
        primary = fit(data, winner)
        fixed = fit(data, winner, True)
        # Root action set in the no-review ablation contains all 7 final splits.
        result[str(off)] = dict(
            rounds=rounds,
            training_tasks=len(data),
            validation_tasks=len(valid),
            primary=primary,
            fixed=fixed,
            constant=fit(data, (), True),
            frozen_scores=dict(
                fixed=score(fixed, valid), primary=score(primary, valid)
            ),
        )
    put(DIR / "rule.json", result)
    put(DIR / "lock.json", lock())


def lock():
    if read(HOME / "lock.json") != seal():
        raise ValueError("initial freeze drift")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in (
            Path(__file__),
            DIR / "rule.json",
            HOME / "lock.json",
            HOME / "bbob.json",
        )
    }


def run(f, design, rev, rule, silent=False, forced=None):
    raw, arms, c = case(f, design, rev)
    past = [[0], [0]]
    best = [min(raw)] * 2
    log = []
    while True:
        i, j = [len(z) - 1 for z in past]
        if i + j == 6:
            break
        if forced is not None:
            a, b = forced[len(log)]
        else:
            sig = (
                features(c, *past)
                if not silent
                else features(c, [0] * (i + 1), [0] * (j + 1))
            )
            a, b = lookup(rule, i, j, sig)
        if min(a, b) < 0 or not 1 <= a + b <= 6 - i - j:
            raise ValueError("overspend")
        log.append([a, b])
        for h, w in enumerate((a, b)):
            for _ in range(w):
                best[h] = min(best[h], f(arms[h][len(past[h]) - 1]))
                past[h].append(scaled(raw, best[h]))
    if f.state.evaluations != 18:
        raise ValueError("budget")
    return log1p(max(0.0, min(best) - f.optimum.y)), log


def assess(off, dimensions):
    rules = read(DIR / "rule.json")[str(off)]
    prior = policies(off)
    rows = []
    for f, design, rev, (fid, d, inst) in stream(off, range(6, 16), dimensions):
        ans = {}
        plans_ = {}
        for name, candidate in (
            ("primary", "primary"),
            ("fixed", "fixed"),
            ("constant", "constant"),
            ("silent", "primary"),
        ):
            ans[name], plans_[name] = run(
                f, design, rev, rules[candidate], name == "silent"
            )
        for name, p in (
            ("near", 0 if rev else 6),
            ("far", 6 if rev else 0),
            ("equal", 3),
            ("greedy", "greedy"),
            ("balanced", prior["balanced"]),
            ("first", prior["2"]),
        ):
            ans[name] = live(f, design, p, rev)[0]
        rows.append((fid, d, inst, rev, ans, plans_))
    # Same function, dimension, order and exact purchased batches. Shuffle
    # plans across instances. This check needs complete decisions, not at inference.
    plans_by_case = {(fid, d, s, r): p["primary"] for fid, d, s, r, a, p in rows}
    for (f, design, r, idx), (fid, d, s, rev, ans, p) in zip(
        stream(off, range(6, 16), dimensions), rows
    ):
        if (fid, d, s) != idx or rev != r:
            raise ValueError("case")
        forced = plans_by_case[fid, d, 6 + (s - 5) % 10, r]
        ans["yoked"] = run(f, design, r, None, forced=forced)[0]

    def aggregate(rows):
        sums = {k: round(sum(z[4][k] for z in rows) / len(rows), 7) for k in rows[0][4]}
        stats = Counter()
        for *_, a, p in rows:
            w = p["primary"]
            stats["reopen"] += int(len(w) > 1)
            stats["changed"] += int(w != p["silent"])
            stats["reviews"] += len(w)
            stats["reverse"] += int(
                any(
                    x > 0 and y2 > 0 or y > 0 and x2 > 0
                    for (x, y), (x2, y2) in zip(w, w[1:])
                )
            )
            stats["first_" + str(sum(w[0]))] += 1
            stats["wins"] += int(a["primary"] < a["near"])
            stats["harms"] += int(a["primary"] > a["near"])
        return dict(n=len(rows), mean=sums, counts=stats)

    return dict(
        combined=aggregate(rows),
        orientation=[aggregate([z for z in rows if z[3] == v]) for v in (False, True)],
        by_function=[aggregate([z for z in rows if z[0] == u]) for u in range(1, 25)],
    )


def blind():
    if lock() != read(DIR / "lock.json"):
        raise ValueError("second freeze")
    results = {}
    for off in (False, True):
        for dims in (DIMS, (3, 20)):
            doc = assess(off, dims)
            results[str((off, dims))] = doc
            print(off, dims, doc["combined"], flush=True)
    put(DIR / "verdict.json", results)


if __name__ == "__main__":
    if sys.argv[1] == "train":
        train()
    elif sys.argv[1] == "blind":
        blind()
    else:
        raise ValueError("stage")
