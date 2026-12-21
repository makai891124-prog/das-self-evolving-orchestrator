"""Matched searches. Each expression generates a point from the ranked paid history."""

from .history import *
import ioh
from functools import lru_cache


def candidate(terms):
    if not isinstance(terms, list) or not 1 <= len(terms) <= 6:
        raise ValueError("size")
    c = Counter()
    for i, j in terms:
        if type(i) != int or type(j) != int or not 0 <= i < 14 or not -16 <= j <= 16:
            raise ValueError("range")
        c[i] += j
    v = tuple((i, a) for i, a in sorted(c.items()) if a)
    if not v or any(abs(a) > 16 for _, a in v) or len(v) == 1 and v[0][1] == 8:
        raise ValueError("null or direct copy")
    return v


def parse(txt):
    try:
        rows = json.loads(txt.strip().strip(chr(96)).removeprefix("json"))
    except ValueError:
        return []
    res = []
    if type(rows) == list:
        for q in rows[:8]:
            try:
                res.append(candidate(q))
            except (ValueError, TypeError):
                pass
    return res


def point(terms, X):
    return [
        max(-5.0, min(5.0, sum(k * X[i][j] for i, k in terms) / 8.0))
        for j in range(len(X[0]))
    ]


def mutate(rng, parents):
    while True:
        if parents and rng.random() < 0.78:
            z = list(rng.choice(parents))
            i = rng.randrange(len(z))
            x, y = z[i]
            op = rng.randrange(4)
            if op == 0:
                z[i] = (rng.randrange(14), y)
            if op == 1:
                z[i] = (x, y + rng.choice([-4, -2, -1, 1, 2, 4]))
            if op == 2:
                z.pop(i)
            if op == 3:
                z.append((rng.randrange(14), rng.randint(-8, 8)))
        else:
            z = [
                (rng.randrange(14), rng.randint(-8, 8))
                for _ in range(rng.randint(1, 4))
            ]
        try:
            return candidate(z)
        except ValueError:
            pass


def choose(scores, indices, n):
    @lru_cache(None)
    def loss(plan):
        return sum(min(scores[v][j] for v in plan) for j in indices)

    plan = ()
    for _ in range(n):
        plan = min(
            (tuple(sorted((*plan, v))) for v in scores if v not in plan),
            key=lambda p: (loss(p), p),
        )
    while True:
        variants = [
            tuple(sorted((*plan[:i], *plan[i + 1 :], v)))
            for i in range(n)
            for v in scores
            if v not in plan
        ]
        nxt = min([plan] + variants, key=lambda p: (loss(p), p))
        if loss(nxt) >= loss(plan):
            return plan
        plan = nxt


def budget():
    report, cases = check()
    # Remove duplicate orientations before any fit. The sorted paid points
    # of one orientation are available. Hold out entire objective functions.
    examples = []
    split = [[], []]
    for idx, rev, rows, alternatives in cases:
        if rev:
            continue
        fid, d, ins = idx
        f = ioh.get_problem(
            fid, dimension=d, instance=ins, problem_class=ioh.ProblemClass.BBOB
        )
        split[int(fid % 4 == 0)].append(len(examples))
        examples.append(
            (
                f,
                [x for v, x in rows],
                rows[0][0],
                alternatives[tuple(report["challenge"])],
            )
        )
    return examples, split, sum(report["challenge"])


def evolve(folder=None):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(BASE / "generation.json")
    trials, (train, val), n = budget()
    out = dict(discovery=len(train), validation=len(val), queries_per_point=len(trials))
    for model in (False, True):
        rng = Random(270102)
        scores = {}
        source = {}
        incumbent = ()
        history = []
        feedback = ""
        for generation in range(4):
            pool = []
            if model:
                for k in range(2):
                    prompt = (
                        "Create new vector queries to minimize a black box. Of 14 evaluated points indexed by objective rank, 0 is best, 13 worst. All are in a box from -5 to 5. The last two purchases did not improve. Removing past model proposals left the same actions. "
                        "Invent diverse NEW points beyond choosing between the two offered samplers. A point is a sparse list of [rank,integer coefficient] pairs. Its vector is the weighted sum divided by 8 and clipped to the box. Use 1 to 6 pairs per point and coefficients -16 to 16. Avoid copying an old point exactly. "
                        + feedback
                        + " Return only a JSON array of four such point lists. "
                        + (
                            "Try to falsify the previous plan with a different geometric idea."
                            if k
                            else "Aim for performance over many functions."
                        )
                    )
                    raw = request(
                        folder,
                        book,
                        "g%d_%d" % (generation, k),
                        prompt,
                        270501 + generation * 10 + k,
                        185,
                        0.38 + 0.1 * generation + 0.08 * k,
                    )
                    for v in parse(raw):
                        if v not in scores and v not in pool and len(pool) < 8:
                            pool.append(v)
            gifted = len(pool)
            while len(pool) < 16:
                v = mutate(rng, incumbent)
                if v not in scores and v not in pool:
                    pool.append(v)
            for i, v in enumerate(pool):
                source[v] = "model" if i < gifted else "mutation"
                # One actual black-box evaluation per unique symbolic proposal per case.
                scores[v] = [
                    round(
                        1e6 * log1p(max(0.0, min(best, f(point(v, x))) - f.optimum.y))
                    )
                    for f, x, best, _ in trials
                ]
            incumbent = choose(scores, train, n)

            def audit(part):
                change = [
                    round(1e6 * trials[j][3]) - min(scores[q][j] for q in incumbent)
                    for j in part
                ]
                return [
                    sum(change),
                    sum(v > 0 for v in change),
                    sum(v < 0 for v in change),
                ]

            credit = [
                sum(
                    min(scores[q][j] for q in incumbent if q != v)
                    - min(scores[q][j] for q in incumbent)
                    for j in train
                )
                for v in incumbent
            ]
            fit = audit(train)
            feedback = (
                "Previous selected points "
                + json.dumps(incumbent)
                + " with marginal loss reductions "
                + str(credit)
                + " and wins/losses against strongest observed static competitor "
                + str(fit[1:])
                + "."
            )
            row = dict(
                generation=generation,
                gifted=gifted,
                plan=incumbent,
                sources=[source[v] for v in incumbent],
                marginals=credit,
                fit=fit,
                validation=audit(val),
            )
            history.append(row)
            print(
                model,
                generation,
                gifted,
                fit,
                row["validation"],
                row["sources"],
                flush=True,
            )
        winner = max(history, key=lambda h: (h["validation"][0], h["fit"][0]))
        out[str(model)] = dict(
            history=history,
            winner=winner,
            unique=len(scores),
            evaluations=sum(f.state.evaluations for f, _, _, _ in trials),
        )
        if out[str(model)]["evaluations"] != len(scores) * len(trials):
            raise ValueError("price drift")
        for f, *_ in trials:
            f.reset()
    put(BASE / "generation.json", book)
    put(BASE / "plans.json", out)


if __name__ == "__main__":
    evolve(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
