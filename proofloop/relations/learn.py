"""Counterexample-directed observation search. An ordering, never a settlement certificate."""

from .grow import *
from ..renew.replay import move
from random import Random
from fractions import Fraction
from hashlib import sha256


def unknown(v):
    s = SOURCES[v[8]]
    k = (s, s, v[9])
    p = v[:8] + (0,)
    return (
        len(set(MAP[str(((14, 23)[v[10]], bool(v[11])))])) > 1
        and not query("Y", k, p)
        and not query("+", k, p)
    )


def history():
    doc = read(ROOT / "experiments.json")
    return list(map(tuple, doc["anchors"])), list(map(tuple, doc["points"]))


def candidates(seed, points, n):
    # New state combinations, before looking at the next data source.
    rng = Random(seed)
    used = set(points)
    out = []
    for _ in range(50000):
        v = tuple(rng.choice(tuple(sorted({0, *vs}))) for vs in LEVELS)
        if v not in used and unknown(v):
            out.append(v)
            used.add(v)
            if len(out) == n:
                return out
    raise ValueError("design exhausted")


@lru_cache(None)
def emission(v, side):
    return move(
        SOURCES[v[8]],
        v[9],
        v[6 + side],
        v[4 + side],
        0,
        v[:4] if not side else (0,) * 4,
    )


def observe_one(v, feature):
    name, *args = feature
    if name == "raw":
        return v[args[0]]
    if name == "model":
        return observe(models()[args[0]], v)
    if name == "response":
        side, patch = args
        return emission(change(v, patch), side)
    raise ValueError(name)


@lru_cache(None)
def models():
    return [
        x["text"]
        for k, x in read(ROOT / "generation.json").items()
        if k.endswith("obs")
    ]


def synthesize(anchors, obs):
    fail = {v for v, r in obs.items() if min(r) < 0}
    contacts = [(a, w) for a in anchors for w in minimal(a, obs, fail)]
    # Perturbations come from both breaking a reference and undoing a break.
    patches = {()}
    for a, w in contacts:
        for v, z in [(a, w), (w, a)]:
            changed = support(v, z)
            patches.add(changed)
            patches.update((q,) for q in changed)
    features = [["raw", i] for i in range(12)]
    for i, s in enumerate(models()):
        if "error" not in test(s, obs):
            features.append(["model", i])
    for p in sorted(patches):
        for side in range(2):
            features.append(["response", side, p])
    return features, contacts


def fit(data, features):
    # Greedy reduction of opposite-label pairs. Stop automatically if a cell has
    # no conflicts or no further observation can refine it.
    V = sorted(data)
    values = []
    for f in features:
        values.append([observe_one(v, f) for v in V])
    y = [sum(x < 0 for x in data[v]) for v in V]
    m = len(data[V[0]])

    def grow(ids):
        n = len(ids) * m
        p = sum(y[i] for i in ids)
        best = (p * (n - p), 0)
        result = dict(hits=p, n=n)
        if p == 0 or p == n or len(ids) == 1:
            return result
        selected = None
        for j, col in enumerate(values):
            groups = defaultdict(list)
            for i in ids:
                groups[col[i]].append(i)
            if len(groups) == 1:
                continue
            # Weighted Gini, penalize additional categories on exact ties.
            a = Fraction(0)
            for cell in groups.values():
                s = sum(y[i] for i in cell)
                a += Fraction(s * (m * len(cell) - s), m * len(cell))
            score = (a * n, len(groups))
            if score < best:
                best = score
                selected = (j, groups)
        if selected:
            j, groups = selected
            result.update(
                feature=features[j],
                children={str(k): grow(cell) for k, cell in groups.items()},
            )
        return result

    return grow(range(len(V)))


def risk(tree, v):
    while "feature" in tree:
        z = str(observe_one(v, tree["feature"]))
        if z not in tree["children"]:
            break
        tree = tree["children"][z]
    return Fraction(tree["hits"], tree["n"])


def summary(tree):
    f = Counter()

    def visit(z):
        if "feature" in z:
            f[str(z["feature"])] += 1
            for w in z["children"].values():
                visit(w)

    visit(tree)
    return f


def score(ys, obs):
    # Same number of complete streams for every selection. Tie order fixed before looking.
    order = sorted(obs, key=lambda v: (-ys[v], v))
    k = len(order) // 4

    def tally(rows):
        return sum(sum(x < 0 for x in obs[v]) for v in rows)

    return dict(
        tested=k,
        probes=k * len(obs[order[0]]),
        hits=tally(order[:k]),
        all=tally(order),
        distinct=sum(min(obs[v]) < 0 for v in order[:k]),
        predictedQuiet=sum(ys[v] == 0 for v in order),
        overturned=sum(ys[v] == 0 and min(obs[v]) < 0 for v in order),
        first=next((v for v in order if ys[v] == 0 and min(obs[v]) < 0), None),
        order=sha256(json.dumps(order[:k]).encode()).hexdigest(),
    )


def rank(policy, V):
    # No blind outcomes or test stream information available to ranking.
    train = policy["training"]

    def knn(v):
        distance = lambda z: sum(abs(x - y) for x, y in zip(v, z[0]))
        return sum(z[1] for z in sorted(train, key=distance)[:5])

    shuffled = sorted(V)
    Random(249811).shuffle(shuffled)
    out = dict(
        random={v: i for i, v in enumerate(shuffled)}, nearest={v: knn(v) for v in V}
    )
    for label, tree in policy["trees"].items():
        out[label] = {v: risk(tree, v) for v in V}
    return out


def measure(obs, ranks):
    return {k: score(ys, obs) for k, ys in ranks.items()}


def train(cache):
    anchors, points = history()
    dev = {v: () for v in points}
    log = []
    ids = list(product((False, True), range(6)))
    used = list(points)
    for i, tag in enumerate(NEW):
        bank = routes(replay(cache, tag))
        more = candidates(243001 + i, used, 192)
        used.extend(more)
        if i:
            before = rank(policy, more)
        for v, z in matrix(points, bank, ids).items():
            dev[v] += z
        features, contacts = synthesize(anchors, dev)
        train = {v: r for v, r in dev.items() if unknown(v)}
        trees = {
            k: fit(train, pool)
            for k, pool in [
                ("raw", features[:12]),
                ("unmodified", [f for f in features if f[0] != "response" or not f[2]]),
                ("learned", features),
            ]
        }
        policy = dict(
            trees=trees, training=[(v, sum(x < 0 for x in r)) for v, r in train.items()]
        )
        pred = rank(policy, more)
        obs = matrix(more, bank, ids)
        result = measure(obs, pred)
        features_used = summary(trees["learned"])
        log.append(
            dict(
                stage=tag,
                contacts=len(contacts),
                features=len(features),
                used=features_used,
                score=result,
                preupdate=measure(obs, before) if i else {},
            )
        )
        print(
            tag,
            len(contacts),
            len(features),
            features_used.most_common(5),
            {k: [z["hits"], z["overturned"]] for k, z in result.items()},
            flush=True,
        )
    # Freeze all policies. Carry the strongest ordering on development probes.
    perf = {k: sum(z["score"][k]["hits"] for z in log) for k in result}
    policy.update(
        rounds=log,
        chosen=max(perf, key=perf.get),
        validation=perf,
        withheld=[candidates(248880, used, 384)],
    )
    print(perf, policy["chosen"])
    put(ROOT / "order.json", policy)


if __name__ == "__main__":
    train(Path(sys.argv[1]))
