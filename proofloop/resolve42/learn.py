"""Online policy induction and SIM-style records. Memory is visible only to the optimizer."""

from .invent import *
from copy import deepcopy


@lru_cache(None)
def proposals():
    return read(HOME / "features.json")["accepted"]


@lru_cache(25000)
def enrich(x):
    return list(x) + [score(q, x) for q in proposals()]


def expanded(x):
    return enrich(tuple(x))


def descend(node, x, reverse=-1):
    while isinstance(node, list):
        j, k, l, r = node
        node = l if (x[j] <= k) != (j == reverse) else r
    return node


def plan(h, r, attack=-1):
    a = descend(h[0], expanded(r["init"]), attack)
    b = descend(h[a + 1], expanded(r["mid"][a]), attack)
    return 4 * a + b


def leaves(node):
    if not isinstance(node, list):
        return []
    return [node[0]] + leaves(node[2]) + leaves(node[3])


def fields(h):
    return [k for node in h for k in leaves(node)]


def tree(X, Y, depth, minimum, eligible, tie):
    # Maximize the empirical action value of a one-step split. Ties keep the current rule.
    order = [tie] + [i for i in range(4) if i != tie]

    def go(ids, left):
        benefits = Y[ids]
        total = benefits.sum(axis=0)
        a = max(order, key=lambda k: total[k])
        if left == 0 or len(ids) < 2 * minimum:
            return a
        best = int(total[a])
        split = None
        for j in eligible:
            v = X[ids, j]
            ix = np.argsort(v, kind="stable")
            u = v[ix]
            at = np.flatnonzero(u[:-1] < u[1:])
            at = at[(at >= minimum - 1) & (at < len(ids) - minimum)]
            if not len(at):
                continue
            z = np.cumsum(benefits[ix], axis=0)[at]
            val = z.max(axis=1) + (total - z).max(axis=1)
            k = int(np.argmax(val))
            if int(val[k]) > best:
                best = int(val[k])
                split = (j, int(u[at[k]]))
        if not split:
            return a
        j, k = split
        yes = X[ids, j] <= k
        return [j, k, go(ids[yes], left - 1), go(ids[~yes], left - 1)]

    return go(np.arange(len(Y)), depth)


def value(r, p):
    return r["table"][p // 4][p % 4]


def cmp(v, w):
    return int(v > w) - int(v < w)


def name(r):
    return "/".join(map(str, r["idx"]))


def propose(data, history, model):
    # Same training cases, edit count and optimization budget for all four conditions.
    groups = Counter(r["idx"][0] for r in data)
    concern = Counter()
    penalty = Counter()
    bad = Counter()
    for key, attempts in history.items():
        a, b = map(int, key.split(">"))
        concern[a] += 1
        for t in attempts:
            for tag, net in t["by_domain"].items():
                bad[tag] += max(0, -net)
            if t["damage"] < 0:
                penalty[t["column"]] -= t["damage"]
    forbidden = penalty.most_common(1)[0][0] if penalty else -1
    T = np.array([r["table"] for r in data], dtype=np.int64)
    D = T.diagonal(axis1=1, axis2=2)
    X = [
        np.array([expanded(r["init"] if i == 0 else r["mid"][i - 1]) for r in data])
        for i in range(5)
    ]
    names = [r["idx"][0] for r in data]
    arms = []
    for i, depth in enumerate([1, 2, 2, 3]):
        w = np.array(
            [max(1, 120 // groups[t]) if i == 1 else 1 for t in names], dtype=np.int64
        )
        if i > 0:
            w *= np.array([1 + min(2, bad[t] // 3) for t in names])
        cols = [
            j
            for j in range(X[0].shape[1] if model else len(FIELD))
            if i == 3 or j != forbidden
        ]
        k = max(12, len(data) // (7 + 4 * i))
        Y = D + 12 * np.sign(D - D[:, 0:1])
        h = [tree(X[0], Y * w[:, None], depth, k, cols, 0)]
        for a in range(4):
            Z = T[:, a, :]
            # A remembered issue reopens the corresponding second-half decision.
            factor = 18 if concern[a] and i > 0 else 8
            Y = Z + factor * np.sign(Z - D[:, a : a + 1])
            h.append(tree(X[a + 1], Y * w[:, None], max(1, depth - 1), k, cols, a))
        arms.append(h)
    return arms


def sign_record(r, old, new):
    return cmp(value(r, new), value(r, old))


def predict(parent, h, features):
    # No outcome or table fields may reach this stage.
    assert all(set(x) == {"init", "mid", "idx"} for x in features)
    return [[name(r), plan(parent, r), plan(h, r)] for r in features]


def grade(data, proposal, history):
    differences = []
    by_domain = Counter()
    risk = 0
    for r, (key, p, q) in zip(data, proposal, strict=True):
        assert key == name(r)
        v = sign_record(r, p, q)
        by_domain[r["idx"][0]] += v
        differences.append(v)
        if p != q:
            cause = str(q // 4) + ">" + str(q % 4)
            past = history.get(cause, [])
            if past and sum(x["net"] for x in past) < 0:
                risk += 1
    total = sum(differences)
    worst = total - max(by_domain.values())
    criterion = 2 * total + worst - risk // 8
    return dict(
        net=total,
        worst=worst,
        by_domain=dict(by_domain),
        criterion=criterion,
        risks=risk,
    )


def refute(h, data):
    actual = [plan(h, r) for r in data]
    alternatives = []
    for j in sorted(set(fields(h))):
        alt = [plan(h, r, j) for r in data]
        dif = [sign_record(r, b, a) for r, a, b in zip(data, actual, alt)]
        alternatives.append(
            dict(
                column=j,
                damage=sum(dif),
                gain=sum(v == 1 for v in dif),
                loss=sum(v < 0 for v in dif),
                changed=sum(x != y for x, y in zip(actual, alt)),
            )
        )
    return alternatives


def optimize(rows, arm, model, initial=None, carried=None):
    history = deepcopy(carried or {})
    h = initial or [0, 0, 1, 2, 3]
    rounds = []
    snapshots = []

    # All designs of a given target, including the shared history, stay together.
    def block(r):
        return r["idx"][3] % 5

    for stage in range(1, 5):
        train = [r for r in rows if block(r) < stage]
        test = [r for r in rows if block(r) == stage]
        obs = [{k: r[k] for k in ("idx", "init", "mid")} for r in test]
        options = propose(train, history, model)
        forecasts = [predict(h, opt, obs) for opt in options]
        # Hash all proposed revisions and named fix targets before looking up outcomes.
        manifest = digest([options, forecasts])
        checks = [grade(test, p, history) for p in forecasts]
        best = max(
            range(len(options)),
            key=lambda j: (checks[j]["criterion"], -len(fields(options[j]))),
        )
        selected = checks[best]["criterion"] > 0 and checks[best]["net"] > 0
        record = dict(
            round=stage,
            source=rows[0]["idx"][1],
            arm=arm,
            before=digest(h),
            manifest=manifest,
            checks=checks,
            edit=best if selected else None,
            attempts=[],
        )
        if selected:
            h = options[best]
            attacks = refute(h, test)
            record["counterfactuals"] = attacks
            breaker = min(
                attacks, key=lambda v: v["damage"], default=dict(column=-1, damage=0)
            )
            # Every changed proposed plan is an explicit pre-evaluation forecast of a fix.
            problems = defaultdict(list)
            for idx, (key, p, q) in enumerate(forecasts[best]):
                if p != q:
                    problems[str(q // 4) + ">" + str(q % 4)].append((idx, key, p, q))
            for cause, edits in problems.items():
                context = Counter()
                events = []
                for idx, key, p, q in edits:
                    v = sign_record(test[idx], p, q)
                    events.append([key, p, q, v])
                    context[test[idx]["idx"][0]] += v
                attempt = dict(
                    round=stage,
                    source=record["source"],
                    issue=cause,
                    rationale="Test second-half retention or replacement against the incoming route on paid prefixes",
                    program=digest(h),
                    forecast_and_result=events,
                    net=sum(context.values()),
                    by_domain=dict(context),
                    column=breaker["column"],
                    damage=breaker["damage"],
                )
                record["attempts"].append(attempt)
                if arm == "full":
                    history.setdefault(cause, []).append(attempt)
                if arm == "issue":
                    history.setdefault(cause, [])
        record["after"] = digest(h)
        rounds.append(record)
        snapshots.append(h)
        print(
            arm,
            model,
            stage,
            [c["net"] for c in checks],
            record["edit"],
            len(history),
            digest(h)[:10],
            flush=True,
        )
    return snapshots, history, rounds


def evolve(folder):
    inputs = grid(folder)
    src, tgt = [[r for r in inputs if r["idx"][1] == b] for b in (0, 1)]
    archive = {}
    saved = {}
    for model in [True, False]:
        ss, mem, log = optimize(src, "full", model)
        label = "source" if model else "source_no_model"
        saved[label] = ss
        archive[label] = log
        for arm in ["cold", "transfer", "issue", "full"] if model else ["full"]:
            label = arm if model else "no_model"
            prior = (
                mem if arm == "full" else {k: [] for k in mem} if arm == "issue" else {}
            )
            seq, history, events = optimize(
                tgt, arm, model, None if arm == "cold" else ss[-1], prior
            )
            saved[label] = seq
            archive[label] = events
            if label == "full":
                put(HOME / "memory.json", history)
    put(HOME / "controllers.json", saved)
    put(HOME / "revisions.json", archive)


if __name__ == "__main__":
    evolve(Path(sys.argv[1]))
