"""Learn a finite duration and a stopping threshold with held-out online receipts."""

from .past import *
import random


def data(folder):
    stash = ROOT / "observations.json"
    if folder:
        A = []
        for t, k, n, h in read(ROOT / "meter.json"):
            with gzip.open(folder / f"{t}{k}.gz", "rt", encoding="utf8") as fp:
                rs = json.load(fp)
            assert digest(rs) == h
            A.extend(rs)
        if not stash.exists():
            stash.write_bytes((json.dumps(A, separators=(",", ":")) + "\n").encode())
        assert A == read(stash)
    A = read(stash)
    table = audit.unpack()[0]
    out = []
    ptr = 0
    for t, k, n, h in read(ROOT / "meter.json"):
        assert digest(A[ptr : ptr + n]) == h
        ptr += n
    assert ptr == len(A)
    for idx, options in A:
        tag, k, i, j, bare = idx
        rec = table[tag, k][4 * i + j][("main", "bare")[bare]]
        w, l = [int(rec[s], 16) for s in ("win", "loss")]
        arrival = (list(panel.SIZES).index(tag) + 3 * int(k[0]) + i) % 5
        out.append(
            (arrival, idx, [(c, x, audit.value(w, l, c)) for c, x in options], w, l)
        )
    return out


def grow_forest(samples, wide):
    # Random split proposals, integer thresholds and integer leaf means.
    X = np.array([x for c, x, y in samples], dtype=np.int64)
    y = np.array([y for c, x, y in samples], dtype=np.int64)
    rng = random.Random(4511 + len(y))
    cols = list(range(X.shape[1] if wide else 32))

    def build(ids, depth):
        n = len(ids)
        Y = y[ids]
        a = int(Y.sum())
        if depth and n >= 32 and np.any(Y != Y[0]):
            f = rng.sample(cols, 14)
            cuts = X[[rng.choice(ids) for i in f], f]
            m = X[np.ix_(ids, f)] <= cuts
            u = m.sum(axis=0)
            v = n - u
            g = (Y[:, None] * m).sum(axis=0) * n - a * u
            score = np.where(
                (u >= 8) & (v >= 8), g.astype(float) ** 2 / np.maximum(1, u * v), 0
            )
            j = int(score.argmax())
            if score[j] > 0:
                z = m[:, j]
                return [
                    int(f[j]),
                    int(cuts[j]),
                    build(ids[z], depth - 1),
                    build(ids[~z], depth - 1),
                ]
        return (1000 * a) // (n + 6)

    return [build(np.arange(len(y)), 7) for _ in range(36)]


def predict(forest, x):
    total = 0
    for node in forest:
        while type(node) == list:
            node = node[2 + (x[node[0]] > node[1])]
        total += node
    return total // len(forest)


def select(pred, threshold):
    # An interval can start only when the controller has seen that step's candidates.
    chosen = 0
    score = threshold
    for c, z in pred:
        if chosen and next(i for i, m in enumerate(SCHEDULES[c]) if m) != next(
            i for i, m in enumerate(SCHEDULES[chosen]) if m
        ):
            break
        if z > score:
            chosen = c
            score = z
    return chosen


def grade(receipts, theta):
    vals = []
    actions = 0
    recovered = 0
    example = None
    for idx, p, w, l in receipts:
        c = select(p, theta)
        y = audit.value(w, l, c)
        if c:
            actions += 1
        if y < 0 and not example:
            example = [idx, c]
        if y > 0 and not w & audit.MONO:
            recovered += 1
        vals.append(y)
    return dict(
        theta=theta,
        result=counts(vals),
        actions=actions,
        necessary=recovered,
        example=example,
    )


def optimize(rows, key):
    scores = [grade(rows, t) for t in range(-100, 201, 10)] + [grade(rows, 1000)]
    if key == "seek":
        return max(
            scores,
            key=lambda q: (q["necessary"], q["result"][0] - q["result"][1], q["theta"]),
        )
    return max(
        scores,
        key=lambda q: (
            q["result"][0] - q["result"][1],
            q["necessary"],
            -q["actions"],
            -abs(q["theta"]),
        ),
    )


def run(folder):
    rows = data(folder)
    log = []
    past = []
    oob = {"full": [], "small": []}
    theta = dict(full=0, small=0, seek=0)
    winners = []
    for i in range(5):
        block = [r for r in rows if r[0] == i]
        test = {}
        after = {}
        if i:
            for key, forest in models.items():
                cases = [
                    (idx, [(c, predict(forest, x)) for c, x, y in opts], w, l)
                    for _, idx, opts, w, l in block
                ]
                oob[key].extend(cases)
                for k in [key, "seek"] if key == "full" else [key]:
                    test[k] = grade(cases, theta[k])
                    after[k] = optimize(oob[key], k)
                    theta[k] = after[k]["theta"]
                    if k == "full":
                        winners.extend(
                            [
                                [idx, select(pred, test[k]["theta"])]
                                for idx, pred, w, l in cases
                            ]
                        )
        past += block
        examples = [trial for _, idx, opts, w, l in past for trial in opts]
        models = {k: grow_forest(examples, k == "full") for k in oob}
        entry = dict(
            stage=i,
            used=len(past),
            examples=len(examples),
            prequential=test,
            recalibrated=after,
        )
        log.append(entry)
        print(
            "DURATION45",
            i,
            len(examples),
            {k: t["result"] for k, t in test.items()},
            theta,
            flush=True,
        )

    def cover(rs):
        return [len(rs), sum(any(y > 0 for c, x, y in z) for _, idx, z, w, l in rs)]

    can = [r for r in rows if r[-2]]
    info = dict(
        all=cover(can), restore=cover([r for r in can if not r[-2] & audit.MONO])
    )
    dest = ROOT / "heads.json"
    blob = dict(
        models=models, history=log, thresholds=theta, limits=info, predictions=winners
    )
    if not dest.exists():
        dest.write_bytes(
            (json.dumps(blob, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )
    assert blob == read(dest)


if __name__ == "__main__":
    run(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
