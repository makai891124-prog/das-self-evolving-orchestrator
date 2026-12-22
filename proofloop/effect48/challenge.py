"""Audit whether a purchase predictor survives as a fixed program, not just as a name."""

from .learn import *


def identity(rule):
    return json.dumps(rule, separators=(",", ":"))


def evaluate(rows, program):
    return [r["rel"][END[predict(program, x)]][2] for r, x in rows]


def generate(folder):
    rows = [(r, expand(r["s"])) for r in history(folder)]
    weights = read(HERE / "weights.json")
    active = {}
    log = []
    incumbent = "[0]"
    for i, obj in enumerate(weights):
        block = [z for z in rows if wave(z[0]) == i]
        # Score all old programs including the previously rejected ones, then
        # expose new candidates. Never give a candidate credit for its birth wave.
        actual = []
        if active:
            for k, v in active.items():
                val = evaluate(block, v)
                v["test"].append(sum(val))
                if k == incumbent:
                    actual = val
        for k, v in obj["models"].items():
            rule = v["rule"]
            active.setdefault(
                identity(rule), dict(born=i, source=k, rule=rule, test=[])
            )

        def rank(k):
            d = active[k]["test"]
            if not d:
                return [0, 0]
            return [sum(d) - max(d), sum(d)]

        incumbent = max(active, key=rank)
        log.append(
            dict(
                n=len(active),
                net=sum(actual),
                leader=active[incumbent]["rule"],
                rank=rank(incumbent),
                birth=active[incumbent]["born"],
            )
        )
    choice = weights[-1]["winner"]
    model = weights[-1]["models"].get(choice, dict(rule=[0]))
    challenger = active[incumbent]
    # Independent mechanical falsifiers. A single scalar source may substitute
    # for the selected test. Find the closest one missing its raw input, and
    # a possibly different one that minimizes actual misrouting losses.
    X = np.asarray([x for _, x in rows])
    Y = np.asarray([[r["rel"][a][2] for a in END] for r, x in rows])
    W = np.asarray([wave(r) for r, x in rows])
    p = np.array([predict(model, x) for r, x in rows])
    ban = set(model["rule"][0][1:]) if len(model["rule"]) > 1 else set()
    banned = ban | {
        i + t for i in ban if i < 279 for t in (-186, -93, 93, 186) if 0 <= i + t < 279
    }
    G = Language(X, [["id", i, i] for i in range(321) if i not in banned])
    clone = search(G, np.eye(3, dtype=int)[p], W)[0]
    rival = search(G, Y, W)[0]
    # Automatically select a challenger with identical older evidence and
    # opposite payoff when possible. Longest common feature prefix is reported.
    wrong = []
    for (r, x), a in zip(rows, p):
        chosen = r["rel"][END[a]][2]
        if chosen >= max(r["rel"][j][2] for j in END):
            continue
        bad = [
            (t, y)
            for t, y in rows
            if r["rel"][4][2] * t["rel"][4][2] < 0 and predict(model, y) == a
        ]
        if bad:
            n, t = max(
                (
                    (next((j for j in range(len(x)) if x[j] != y[j]), len(x)), t)
                    for t, y in bad
                ),
                key=lambda z: z[0],
            )
            wrong.append([n, r["idx"], t["idx"]])
    result = dict(
        archive=log,
        guard=challenger,
        model=model,
        clone=clone,
        rival=rival,
        witnesses=sorted(wrong, reverse=True)[:8],
        source=choice,
        blocked=sorted(banned),
        versions=(
            [d["models"][choice]["rule"] for d in weights]
            if choice != "default"
            else []
        ),
    )
    print("REFUTE48", log[-1], challenger, clone, rival, flush=True)
    put(HERE / "challenge.json", result)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
