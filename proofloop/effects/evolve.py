"""Synthesize a virtual continuation and a readout of two execution traces.
No predictions here grant authority to terminate a stream."""

from .source import *
from ..horizon.evolve import request
from ..summit.program import parse, run
from collections import defaultdict


def events(doc):
    return [(i // 8, [e.Event(*x) for x in block]) for i, block in enumerate(doc)]


def catalog(bank):
    # Paired, archived events. The same word can be tested in other contexts.
    return [[list(vars(v).values()) for v in b] for d, b in bank[False, 23, False][0]]


def simulate(v, seq):
    return [tuple(val for _, val in flatten(row)) for row in run_one(v, seq)]


def mask(pair, seq):
    a, b = pair
    # Only relative differences are available. Magnitudes do not transfer.
    x, y = simulate(a, seq), simulate(b, seq)
    return tuple(
        sum(int(l != r) << i for i, (l, r) in enumerate(zip(left, right)))
        for left, right in zip(zip(*x), zip(*y))
    )


def script(doc, word):
    # A synthesized experiment may reorder past inputs. Rebuild a monotone domain clock.
    return events([doc[i] for i in word])


def interpret(text, n):
    node = parse(text, "judge")
    ans = []
    for i in range(1 << n):
        val = run(node, [(i >> j) & 1 for j in range(n)])
        if type(val) not in (int, bool) or not 0 <= val <= 255:
            raise ValueError("output")
        ans.append(int(val))
    return ans


def table(plan):
    return plan.get("map", list(range(256)))


def perceive(P, experiment, doc):
    seq = script(doc, experiment["word"])
    return [mask(p, seq) for p in P]


def column(grid, f):
    m = table(f)
    return [m[r[f["channel"]]] for r in grid]


def order(scores):
    return sorted(range(len(scores)), key=lambda i: -scores[i])


def judge(scores, Y):
    k = len(scores) // 8
    if not k:
        raise ValueError("no probes")
    z = order(scores)[:k]
    return dict(
        tested=k,
        paths=6 * k,
        hits=sum(Y[i] for i in z),
        all=sum(Y),
        missed=sum(y for s, y in zip(scores, Y) if not s),
        quiet=sum(not s for s in scores),
        incorrect=sum(not s and y > 0 for s, y in zip(scores, Y)),
        distinct=sum(Y[i] > 0 for i in z),
    )


def assess(y, features):
    # Deduce conditional risks from replay frequencies. No class can certify stability.
    counts = defaultdict(lambda: [0, 0])
    for d, h in zip(features, y):
        counts[d][0] += h
        counts[d][1] += 6
    rates = {str(d): s * 1000000 // n for d, (s, n) in counts.items()}
    scaled = [rates[str(d)] for d in features]
    return rates, scaled


def rank_observer(plan, grid):
    return [plan["rates"].get(str(d), plan["fallback"]) for d in column(grid, plan)]


def fit_pool(candidates, P, Y, docs, tests):
    # Enumerate exported fields of the actual program state and events, including
    # formerly invisible outputs. Collapse behaviorally identical readouts.
    pool = []
    for origin, idx, word in candidates:
        raw = perceive(P, dict(word=word), docs[idx])
        seen = set()
        for j, x in enumerate(zip(*raw)):
            for name, t in tests:
                vals = tuple(t[a] for a in x)
                if vals in seen or len(set(vals)) < 2:
                    continue
                seen.add(vals)
                rates, scale = assess(Y, vals)
                log = judge(scale, Y)
                # Pair conflicts remaining when a probe cannot tell two states apart.
                brier = sum((s * 6 - y * 1000000) ** 2 for s, y in zip(scale, Y))
                plan = dict(
                    origin=origin,
                    index=idx,
                    word=word,
                    channel=j,
                    rule=name,
                    rates=rates,
                    fallback=sum(Y) * 1000000 // (6 * len(Y)),
                    training=log,
                    brier=brier,
                )
                if name != "trace":
                    plan["map"] = t
                pool.append(plan)
    return pool


def loss(rows):
    return [sum(int(y[1] > 0) for y in group) for group in rows]


def quality(plan):
    return (-plan["training"]["hits"], plan["brier"], len(plan["rates"]))


def plan_text(text):
    word = json.loads(text.strip().strip(chr(96)).removeprefix("json"))
    if (
        type(word) != list
        or len(word) != 8
        or any(type(i) != int or not 0 <= i < 48 for i in word)
    ):
        raise ValueError("word")
    return word


def rare(P, bank, pred, Y, off=False):
    # Find a missed realized decision and use its first divergence to construct
    # a distinguishing word. Cut out the intermediate blocks as a challenge.
    routes_ = bank[False, 23, off]
    for i in sorted(range(len(P)), key=lambda i: pred[i] * 6 - Y[i] * 1000000):
        for u, route in enumerate(routes_):
            first, l, *_ = truth(P[i], route)
            if not l:
                continue
            end = first - 1
            ids = [(t + 8 * u) % 48 for t in range(48)]
            w = ids[max(0, end - 7) : end + 1]
            splice = [ids[0], ids[end - 1], ids[end]]
            return [i, u, first, l], [
                (w + ids[end + 1 :] + ids)[:8],
                (splice + ids)[:8],
            ]
    return [], []


def train(cache, folder=None):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(HOME / "model.json")
    groups = panels()
    logs = read(HOME / "history.json")
    base = (
        "Prior 15 experiments altered zero of 384 predictions. 41 misjudgments: "
        + str(logs["streams"])
        + ". All the mistakes arose from a shadow account without changing live behavior. Compare pairs of machines with identical first purchases. We want to distinguish later changes in actual loss, with the same reference. "
    )
    feedback = ""
    trials = []
    docs = []
    points = []
    Y = []
    stages = []
    methods = [("trace", list(range(256)))]
    pending = []
    for i, tag in enumerate(TESTS):
        bank = routes(restore(tag, cache))
        doc = catalog(bank)
        docs.append(doc)
        group = groups[i]
        labels = loss(outcomes(group, bank, False, 23, False))
        before = {}
        if i:
            for name, plan in chosen.items():
                x = rank_observer(plan, perceive(group, plan, docs[plan["index"]]))
                before[name] = judge(x, labels)
        points.extend(group)
        Y.extend(labels)
        original = list(range(8))
        rng = Random(255320 + i)
        trials += [
            ("prefix", i, original),
            ("random", i, rng.sample(range(48), 8)),
        ] + pending
        # Diversity summaries of already purchased action menus, without future outcomes.
        sig = [[j, len(set(tuple(z[4:]) for z in item))] for j, item in enumerate(doc)]
        name = "round" + str(i)
        msg = (
            base
            + feedback
            + " Design a counterfactual input sequence. Each entry in "
            + str(sig)
            + " is [block id, distinct feedback vectors over available actions]. Output only ONE JSON list of exactly 8 block ids 0 through 47 in execution order. Repetition allowed."
        )
        word = request(
            folder, book, name + "word", msg, 250650 + i, 78, 0.52 + i * 0.08
        )
        errors = []
        try:
            trials.append(("model", i, plan_text(word)))
        except (TypeError, ValueError):
            errors.append("word")
        msg = (
            base
            + feedback
            + " Invent a measurement and refutation rule def judge(d): d is an eight element list of 0 or 1. Index t tells whether a machine output differs between two trajectories at time t. Applied separately to every anonymous output. Return ONE integer 0 to 255 summarizing the distinguishing pattern. No direct loss labels available. Short Python only."
        )
        src = request(
            folder, book, name + "judge", msg, 250770 + i, 204, 0.39 + i * 0.12
        )
        try:
            methods.append((name, interpret(src, 8)))
        except (
            SyntaxError,
            TypeError,
            ValueError,
            KeyError,
            IndexError,
            ArithmeticError,
            AttributeError,
        ):
            errors.append("rule")
        pool = fit_pool(trials, points, Y, docs, methods)
        chosen = {
            k: min([p for p in pool if pred(p)], key=quality)
            for k, pred in [
                ("prefix", lambda p: p["origin"] == "prefix" and p["rule"] == "trace"),
                ("random", lambda p: p["origin"] == "random" and p["rule"] == "trace"),
                ("noModel", lambda p: p["origin"] != "model" and p["rule"] == "trace"),
                ("best", lambda p: True),
            ]
        }
        best = chosen["best"]
        test = perceive(group, best, docs[best["index"]])
        x = rank_observer(best, test)
        evidence, words = rare(group, bank, x, labels)
        pending = [("rebuttal", i, w) for w in words]
        feedback = (
            " Prior best word "
            + str(best["word"])
            + " with measure "
            + best["rule"]
            + " on field "
            + str(best["channel"])
            + " had "
            + str(best["training"])
            + ". Errors "
            + str(errors)
            + "; one adversarial pair [id,rotation,first changed choice,first changed loss] "
            + str(evidence)
            + ". Try to separate that kind of failure."
        )
        info = dict(
            tag=tag,
            attempts=len(pool),
            before=before,
            failures=errors,
            corrective=words,
            evidence=evidence,
            choice=chosen,
        )
        stages.append(info)
        print(name, len(pool), errors, feedback, flush=True)
    sample = next(run_one(points[0][0], events(docs[0])))
    put(HOME / "model.json", book)
    put(
        HOME / "policy.json",
        dict(
            logs=stages,
            schema=[p for p, v in flatten(sample)],
            docs=docs,
            training=Y,
            final=chosen,
        ),
    )


if __name__ == "__main__":
    train(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
