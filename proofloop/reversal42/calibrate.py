"""Learn when an override of the frozen single-feature controller survives changed conditions."""

from .evidence import *
from itertools import product

N = 15
LIMITS = (4, 6, 8, 10, 12, 16)


def base42(x):
    return 1 if x[16] <= 1 else 3


def transform(x):
    return expanded(x[: len(FIELD)]) + x[len(FIELD) :]


def fit(rows, stage, rich):
    t = np.array([r["score"] for r in rows])
    future = np.array(
        [[r["score"][4 * i + base42(r["mid"][i])] for i in range(4)] for r in rows]
    )
    rng = Random(6610300 + stage)
    slots = []
    for k in range(5):
        X = np.array([transform(r["init"] if not k else r["mid"][k - 1]) for r in rows])
        v = future if k == 0 else t[:, 4 * (k - 1) : 4 * k]
        ref = future[:, 0] if k == 0 else future[:, k - 1]
        adv = np.sign(v - ref[:, None])
        choices = list(range(X.shape[1] if rich else len(FIELD) + len(proposals())))
        trees = []
        for i in range(N):
            fields = rng.sample(choices, len(choices) * (2 + i % 3) // 4)
            y = adv * 16 + (v - ref[:, None]) * (i % 2)
            trees.append(
                tree(
                    X,
                    y,
                    2 + i % 3,
                    max(16, len(rows) // (12 + 4 * (i % 3))),
                    fields,
                    0 if not k else k - 1,
                )
            )
        slots.append(trees)
    return slots


def votes(f, x):
    z = transform(x)
    c = Counter(descend(tree, z) for tree in f)
    k = max(range(4), key=lambda i: c[i])
    return (k, c[k])


def use(v, limit, fallback):
    return v[0] if v[1] >= limit else fallback


def verdict(snapshot, state, prior):
    pre, post = snapshot["limits"]
    k = prior[0] + 1 if prior else 0
    v = votes(snapshot["trees"][k], state)
    return use(v, post if prior else pre, base42(state) if prior else 0)


def prepared(h, r):
    return votes(h[0], r["init"]), [votes(h[i + 1], r["mid"][i]) for i in range(4)]


def evaluate(rows, h):
    archive = [prepared(h, r) for r in rows]
    report = []
    for a, b in product(LIMITS, repeat=2):
        groups = Counter()
        domains = Counter()
        total = edits = 0
        for r, (initial, mid) in zip(rows, archive):
            x = use(initial, a, 0)
            y = use(mid[x], b, base42(r["mid"][x]))
            default = base42(r["mid"][0])
            edits += int(4 * x + y != default)
            net = cmp(r["score"][4 * x + y], r["score"][default])
            total += net
            tag, batch, i, j, m, p, o = r["idx"]
            groups[f"{m}_{p}"] += net
            domains[tag] += net
        report.append(
            dict(
                limits=[a, b],
                net=total,
                overrides=edits,
                groups=dict(groups),
                domains=dict(domains),
            )
        )
    return report


def select(trace):
    # Select a margin only from past forward forecasts. Include never overriding as a genuine option.
    stats = []
    for idx, ab in enumerate(product(LIMITS, repeat=2)):
        groups = Counter()
        domains = Counter()
        total = edits = 0
        for report in trace:
            entry = report[idx]
            groups.update(entry["groups"])
            domains.update(entry["domains"])
            total += entry["net"]
            edits += entry["overrides"]
        metric = total - max(domains.values()) + min(groups.values()) * 2
        stats.append(((metric, total, -edits, ab), ab))
    return list(max(stats)[1])


def train(rows, rich):
    # A target has one group assignment, including every prefix, polarity and sister repetition.
    def fold(r):
        t, b, i = r["idx"][:3]
        return (i + b * 3) % 6

    reports = []
    snapshots = []
    for stage in range(1, 6):
        seen = [r for r in rows if fold(r) < stage]
        test = [r for r in rows if fold(r) == stage]
        forest = fit(seen, stage, rich)
        if reports:
            limits = select(reports)
            snapshots.append(dict(trees=forest, limits=limits))
        challenge = evaluate(test, forest)
        reports.append(challenge)
        print(rich, stage, len(seen), len(test), select(reports), flush=True)
    # Final fold measures the last precommitted gate. It does not change that gate.
    return snapshots, reports


def run(folder):
    rows = read(folder / "contexts.json")
    assert digest(rows) == read(REV / "meter.json")["sha"]
    models = {}
    audit = {}
    for rich, name in [(True, "full"), (False, "old")]:
        models[name], audit[name] = train(rows, rich)
    put(REV / "policies.json", models)
    put(REV / "thresholds.json", audit)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
