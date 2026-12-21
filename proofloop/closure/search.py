"""Each contender authors its own state, update, and vector-valued query.
All submitted programs are data for the existing bounded interpreter.
"""

from ..ordered_contest import *
from ..summit.program import parse, run as execute
from functools import lru_cache
from collections import Counter
import ast

HOME28 = Path(__file__).resolve().parent
MATH = HOME28.parents[1] / "horizon10"
SOURCE = HOME28.parent / "summit/program.py"
CONTROL = ["original", "near", "equal", "chosen", "unconditional", "far", "model"]


def ancestors():
    if seal2() != read(HERE / "sealed.json"):
        raise ValueError("prior")
    return [
        MATH / "recourse.json",
        MATH / "options.json",
        HERE / "transfer.json",
        HERE / "counterfactual.json",
        SOURCE,
        HERE / "sealed.json",
        BASE / "lock.json",
    ]


def lessons():
    ancestors()
    d = read(MATH / "options.json")["334"]
    r = read(MATH / "recourse.json")["334,343"]["times"]["2"]
    failures = read(HERE / "transfer.json")
    counter = read(HERE / "counterfactual.json")
    loss = {
        k: round(
            v["overall"]["all"]["chosen"]["mean"] - v["overall"]["all"]["near"]["mean"],
            4,
        )
        for k, v in counter.items()
    }
    loss.update(
        {
            "table"
            + k: round(failures[k]["all"]["chosen"] - failures[k]["all"]["near"], 4)
            for k in ("False", "True")
        }
    )
    return dict(
        previous_vs_local=loss,
        change_in_regret=r["move"],
        missed=d["census"],
        example=list(d["examples"].values())[0],
    )


def rank(paid):
    x = [y for y, _ in paid]
    return [sum(v < y for v in x) for y in x]


@lru_cache(None)
def compile_data(src):
    f = parse(src, "step")
    if len(f.args.args) != 3:
        raise ValueError("signature")
    return f


def apply(src, paid, mem):
    X = [[round(200 * v) for v in x] for _, x in paid]
    y = rank(paid)
    out = execute(compile_data(src), X, y, mem)
    z, m = out
    if (
        type(z) not in (list, tuple)
        or type(m) not in (list, tuple)
        or len(z) != len(X[0])
        or len(m) > 80
        or not all(type(x) == int for x in [*z, *m])
    ):
        raise ValueError("contract")
    return [min(1000, max(-1000, x)) / 200 for x in z], list(m)


def start(task, design, rev):
    task.reset()
    pre, offsets, far = design
    paid = [task.buy(x) for x in pre]
    arms = task.arms(min(paid, key=lambda z: z[0])[1], offsets, far)
    if rev:
        arms = arms[::-1]
    for a in arms:
        paid.append(task.buy(a[0]))
    return paid, arms


def play(task, design, rev, src, mode="live", record=False):
    paid, arms = start(task, design, rev)
    m = []
    frames = []
    err = ""
    for j in range(4):
        before = m
        try:
            z, m = apply(
                src,
                paid[:14] if mode == "stale" else paid,
                [] if mode == "clear" else m,
            )
        except Exception as e:
            if not err:
                err = type(e).__name__ + " " + str(e)[:45]
            z = arms[0][j + 1]
            m = []
        val = task.buy(z)
        if record:
            frames.append((tuple(round(c, 7) for c in val[1]), tuple(m)))
        paid.append(val)
    return task.finish(paid), err, frames


def source_data(cache):
    pins = read(HERE / "transfer.json")["sources"]
    return tables(cache, FRESH, pins)[1]


def training(cache):
    # Only reopened v27 instances. No fresh target is queried here.
    data = source_data(cache)
    for off in (False, True):
        for name, count, cls, d, ins in [
            ("continuous", 24, Black, 5, 26),
            ("bits", 17, Bits, 20, 12),
        ]:
            for i in range(1, count + 1):
                yield name, off, i, cls(i, d, ins), choices(
                    d, 2760000 + i * 10000 + (d + 1) * 100, off
                )
        for i, xy in enumerate(data.values()):
            yield "tables", off, i, Table(xy, 1), choices(
                xy[0].shape[1], 2730000 + i * 10000 + 200, off
            )


def score(v, w):
    return int(v < w - 1e-9) - int(v > w + 1e-9)


def assess(rows, base, src):
    counts = defaultdict(list)
    failures = Counter()
    memory = Counter()
    points = []
    for (name, off, i, task, design), controls in zip(rows, base):
        q, e, z = play(task, design, False, src, record=True)
        if e:
            failures[e] += 1
        counts[name].append([score(q, c) for c in controls])
        memory["distinct_suffix"] += len(set(p for p, m in z))
        memory["writes"] += sum(bool(m) for p, m in z)
        points.append([p for p, m in z])
    wins = {k: [sum(col) for col in zip(*data)] for k, data in counts.items()}
    rates = [mean([sum(r) / len(r) for r in group]) for group in counts.values()]
    return dict(
        errors=failures,
        net_vs_near_then_v27=wins,
        totals=memory,
        quality=round(mean(rates), 7),
        worst=round(min(rates), 7),
        hash=sha256(json.dumps(points).encode()).hexdigest(),
    )


def manage(cache, folder):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(HOME28 / "responses.json")
    prior = lessons()
    rows = list(training(cache))
    controls = [
        [solve(k, t, False, o, d)[0] for k in ("near", "chosen")]
        for _, o, _, t, d in rows
    ]
    history = {}
    results = []
    context = (
        "The previous vector algebra helped continuous tasks but collapsed to repeats on bit strings and failed on tabular search. After moving, reading a result helps only if it opens a useful continuation. Failure report (lower loss better): "
        + json.dumps(prior)
    )
    contract = """Write def step(X,Y,M): in plain Python. Invent BOTH a new representation and how it evolves over four successive decisions, plus a search operation. Minimize an unknown objective across continuous, bit and nearest-unused-row domains. At each call X contains 14 to 17 paid points in chronological order, each a list of d integers in [-1000,1000]. Y lists their current loss ranks, 0 is best, ties allowed. M is your own memory, initially []. Return [new_point, new_memory]. Point must be a list of d integers. It will be clipped, possibly projected to signs or the nearest unused row, evaluated and appended before the next call. Memory must be a list of 0 to 80 integers. No domain identifier. Use only small integers, //, %, comparisons, list comprehensions, min max abs sum len range sorted and .index. One short function only. No imports, floats, randomness, helpers or prose. Never write to the inputs. No exponentiation."""
    best = None
    for t in range(4):
        feedback = ""
        if results:

            def view(k):
                info = history[k]
                return [k, info["errors"], info["net_vs_near_then_v27"], info["totals"]]

            feedback = (
                "Last round [id, errors, net wins vs local then vs old policy by domain, distinct points and memory writes out of "
                + str(4 * len(rows))
                + "]: "
                + json.dumps([view(k) for k in results[-1]["ids"]])
            )
            if best:
                feedback += " Best program so far:\n" + book[best]["text"]
        ids = []
        for j, idea in enumerate(
            (
                "Improve the weakest domain without breaking others.",
                "Invent a different operation and memory from scratch.",
                "Try an efficient simpler hypothesis and challenge the incumbent.",
            )
        ):
            key = f"r{t}p{j}"
            src = request(
                folder,
                book,
                key,
                context + "\n" + feedback + "\n" + contract + " " + idea,
                28100 + 10 * t + j,
                385,
                [0.18, 0.59, 0.38][j],
            )
            stats = assess(rows, controls, src)
            history[key] = stats
            ids.append(key)
            print(
                key,
                stats["errors"],
                stats["quality"],
                stats["worst"],
                stats["totals"],
                stats["net_vs_near_then_v27"],
                flush=True,
            )
        eligible = [k for k, v in history.items() if not v["errors"]]
        if eligible:
            best = max(
                eligible,
                key=lambda k: (
                    history[k]["quality"],
                    history[k]["worst"],
                    -len(book[k]["text"]),
                ),
            )
        results.append(dict(ids=ids, best=best))
        print("round", t, best, flush=True)
    if not best:
        raise ValueError("no functioning controller")
    put(HOME28 / "responses.json", book)
    put(
        HOME28 / "learning.json",
        dict(
            history=history,
            rounds=results,
            selected=best,
            training_cases=len(rows),
            prior=prior,
        ),
    )


if __name__ == "__main__":
    manage(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
