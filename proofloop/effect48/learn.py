"""Generate candidate consequences, learn their predictors, then test the policy
that actually uses each prediction on the next entire unseen wave."""

from .world import *
from ..query47.learn import wave, Language, score, search, feature, choose, language

# Serialized stage order: prior, F1, F2, L1, L2, FL. F2 and L2 retain their incumbents.
END = (2, 4, 5)
EVENTS = [(i, j, d) for i in range(1, 6) for j in range(i) for d in (0, 1, -1)]
VIEWS = ("start", "q50", "q51", "q52", "geometry", "mixed")
LABELS = ("material", "gain", "loss")


def limit(j):
    if j < 93:
        return 0
    if j < 279:
        return 4
    if j < 321:
        return 1 + (j - 279) // 14
    return 5


def forms(width):
    cols = [["id", i, i] for i in range(width)]
    for f, i, j in language(42):
        if f != "id":
            cols.append([f, 279 + i, 279 + j])
    return sorted(
        cols, key=lambda t: max(limit(t[1]), limit(t[2])) if t[0] == "id" else 5
    )


def event(R, i, j, d):
    return abs(R[i][j]) if d == 0 else int(R[i][j] == d)


def key(view, e):
    i, j, d = e
    return f"{view}.{i}.{j}.{d}"


def predict(policy, s):
    if not s:
        return 0
    return choose(policy["rule"], s) if "rule" in policy else 0


def fit(rows):
    X = np.array([expand(r["s"]) for r in rows], dtype=np.int64)
    W = np.array([wave(r) for r in rows])
    Y = np.array([[r["rel"][a][2] for a in END] for r in rows], dtype=np.int64)
    F = forms(X.shape[1])
    lang = Language(X, F)
    labels = np.array([[event(r["rel"], *e) for e in EVENTS] for r in rows], dtype=int)
    # Every stage comparison can be the target. Optimize each split against
    # the training Gini reduction, then learn the best action on each side.
    n = len(W)
    bins = lang.cuts(np.column_stack([np.ones(n, int), labels]), np.zeros_like(W))[0]
    size = bins[0]
    den = size * (n - size)
    valid = den > 0
    tabs = lang.cuts(Y, W)
    totals = tabs[:, :, lang.ends[0]]
    result = {}
    for name in VIEWS:
        w = VIEWS.index(name)
        end = len(F) if w == 5 else sum(t[0] == "id" and limit(t[1]) <= w for t in F)
        k = lang.ends[end - 1] + 1
        for h, e in enumerate(EVENTS):
            rates = bins[1 + h, :k]
            yes = int(labels[:, h].sum())
            gain = np.where(
                valid[:k],
                (rates * n - yes * size[:k]) ** 2 / np.maximum(den[:k], 1),
                -1,
            )
            z = int(np.argmax(gain))
            left = tabs[:, :, z]
            right = totals - left
            i = int(np.argmax(score(left)))
            j = int(np.argmax(score(right)))
            probe = lang.rule(z, 0, 1)
            result[key(name, e)] = dict(
                rule=lang.rule(z, i, j),
                split=probe,
                freq=[
                    [int(rates[z]), int(size[z])],
                    [yes - int(rates[z]), n - int(size[z])],
                ],
            )
    direct, _ = search(lang, Y, W)
    result["direct"] = dict(rule=direct)
    return result


def probability(model, s):
    a, n = model["freq"][choose(model["split"], s)]
    return (a + 1) / (n + 2)


def subset(k, view):
    return k != "direct" and VIEWS.index(k.split(".")[0]) <= VIEWS.index(view)


def online(folder):
    rows = history(folder)
    train = []
    notes = []
    prior = {}
    competitions = []
    forecasts = []
    incumbent = "default"
    for w in range(6):
        block = [r for r in rows if wave(r) == w]
        if prior:
            ledger = Counter()
            loss = Counter()
            examples = []
            for row in block:
                s = expand(row["s"])
                R = row["rel"]
                for k, m in prior.items():
                    a = predict(m, s)
                    ledger[k] += R[END[a]][2]
                    if k != "direct":
                        view, i, j, d = k.split(".")
                        if (i, j) == ("4", "2"):
                            z = event(R, 4, 2, int(d))
                            loss[k] += round(1000000 * (probability(m, s) - z) ** 2)
                a = predict(prior.get(incumbent, {}), s)
                best = max(R[q][2] for q in END)
                if R[END[a]][2] < best:
                    examples.append([row["idx"], a, [R[q][2] for q in END]])
            competitions.append(ledger)
            forecasts.append(loss)
        else:
            examples = []
        previous = incumbent
        train += block
        trained = fit(train)

        def ranking(k):
            values = [d[k] for d in competitions]
            return [sum(values) - (max(values) if len(values) > 1 else 0), sum(values)]

        def pick(allowed):
            return max(allowed, key=ranking)

        choices = {
            view: pick([k for k in trained if subset(k, view)]) for view in VIEWS
        }
        challenger = choices["mixed"]
        incumbent = pick(["default", challenger])
        # A predictive win and a decision win are separate contests.
        heads = {}
        for name, d in zip(LABELS, (0, 1, -1)):
            winner = min(
                [key(v, (4, 2, d)) for v in VIEWS],
                key=lambda k: sum(m[k] for m in forecasts),
            )
            heads[name] = dict(name=winner, model=trained[winner])
        obj = dict(
            wave=w,
            n=len(block),
            prior=previous,
            net=competitions[-1][previous] if w else 0,
            counterexamples=examples[:6],
            miss=len(examples),
            winner=incumbent,
            candidate=challenger,
            ranking=ranking(challenger),
            views=choices,
            heads=heads,
            models=trained,
            contest=dict(competitions[-1]) if w else {},
            forecast=dict(forecasts[-1]) if w else {},
        )
        print(
            "ONLINE48",
            w,
            len(block),
            obj["net"],
            challenger,
            ranking(challenger),
            trained[challenger],
            incumbent,
            flush=True,
        )
        notes.append(obj)
        prior = trained
    put(HERE / "weights.json", notes)
    return notes


if __name__ == "__main__":
    online(Path(sys.argv[1]))
