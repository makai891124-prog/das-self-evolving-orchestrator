"""Model-generated rules for directional effects and a withdrawal-only control.
Train on the original three development groups, never on the five new groups."""

from ..effects.blind import *
from operator import itemgetter, attrgetter
from statistics import median

HERE = Path(__file__).resolve().parent


def sign(x):
    return int(x > 0) - int(x < 0)


def getter(path):
    ops = [itemgetter(q) if type(q) == int else attrgetter(q) for q in path]

    def read_(row):
        for op in ops:
            row = op(row)
        return row

    return read_


def experiment(off):
    archive = read(HOME / ("isolated.json" if off else "policy.json"))
    plan = archive["final"]["audited" if off else "best"]
    return script(archive["docs"][plan["index"]], plan["word"])


def traces(P, seq, extract):
    return [
        tuple(
            tuple(f(r) - f(s) for f in extract)
            for r, s in zip(run_one(a, seq), run_one(b, seq))
        )
        for a, b in P
    ]


def signals(rows, j):
    return [tuple(sign(x[j]) for x in z) for z in rows]


@lru_cache(None)
def function(src):
    return parse(src, "vote")


@lru_cache(None)
def apply(src, x):
    if src == "trace":
        return sum(v * 3**i for i, v in enumerate(x))
    d = run(function(src), list(x))
    if type(d) != int or abs(d) > 1000000:
        raise ValueError("scalar")
    return d


def encode(src, x):
    z = apply(src, x)
    if apply(src, tuple(-q for q in x)) != -z:
        raise ValueError("asymmetric vote")
    return z


def fit_(D, Y):
    # Reversal-equivariant empirical votes. A tie or an unseen code abstains.
    sums = Counter()
    for d, y in zip(D, Y):
        sums[str(abs(d))] += sign(d) * y
    return dict(sums)


def actions(D, sums):
    return [sign(d) * sign(sums.get(str(abs(d)), 0)) for d in D]


def payoff(a, Y):
    # a=+1 switches from the original, all other votes retain the original.
    used = [y for x, y in zip(a, Y) if x > 0]
    return dict(
        changed=len(used),
        net=sum(used),
        wins=sum(y > 0 for y in used),
        harm=sum(y < 0 for y in used),
        abstain=a.count(0),
        opportunity=sum(y for y in Y if y > 0),
    )


def assess_(cam, Y, n):
    gain = []
    for i in range(3):
        pos = slice(i * n, (i + 1) * n)
        g = fit_(cam[: pos.start] + cam[pos.stop :], Y[: pos.start] + Y[pos.stop :])
        gain.append(payoff(actions(cam[pos], g), Y[pos]))
    return gain


def choose(cases):
    # Select on worst held-out group first. The fixed original competes at zero.
    def quality(c):
        r = c["valid"]
        return (
            min(k["net"] for k in r),
            sum(k["net"] for k in r),
            -sum(k["changed"] for k in r),
        )

    return max(cases, key=quality)


def learn(cache, folder=None):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(HERE / "generation.json")
    schema = read(HOME / "policy.json")["schema"]
    groups = panels()[:3]
    banks = [routes(restore(tag, cache)) for tag in TESTS]
    record = {}
    for off in [False, True]:
        seq = experiment(off)
        Z = traces(sum(groups, []), seq, list(map(getter, schema)))
        Y = [
            sum(r[5] for r in g)
            for P, B in zip(groups, banks)
            for g in outcomes(P, B, False, 23, off)
        ]

        def rules(src):
            out = []
            for j in range(len(schema)):
                D = [encode(src, x) for x in signals(Z, j)]
                out.append(
                    dict(
                        src=src,
                        channel=j,
                        valid=assess_(D, Y, len(groups[0])),
                        table=fit_(D, Y),
                    )
                )
            return out

        pool = rules("trace")
        base = choose(pool)
        stages = []
        feedback = ""
        for k in range(3):
            # No model proposals from the tool-enabled run enter the isolated learner.
            key = ("isolated" if off else "full") + str(k)
            prompt = (
                "Design a new distinction for deciding whether to replace an actor. Earlier un-oriented changes included more harm than improvement. "
                + feedback
                + " Write only def vote(d): d is a list of 8 integers -1,0,1 comparing one anonymous output of two executions at successive times. Return one signed integer encoding a meaningful pattern. Reversing all signs must reverse the answer, zeros alone must return zero. Try another temporal pattern. No division, bit operations or imports. Short Python only."
            )
            src = request(
                folder,
                book,
                key,
                prompt,
                255870 + k + int(off) * 100,
                190,
                0.34 + k * 0.11,
            )
            try:
                # Exhaust the full finite input domain before accepting a program.
                for z in product((-1, 0, 1), repeat=8):
                    encode(src, z)
                submitted = rules(src)
                pool.extend(submitted)
                result = choose(submitted)
                info = [r["net"] for r in result["valid"]]
            except (
                ArithmeticError,
                AttributeError,
                TypeError,
                ValueError,
                IndexError,
                SyntaxError,
                KeyError,
            ) as exc:
                info = type(exc).__name__
            best = choose(pool)
            feedback = (
                "Last proposal "
                + src[:370]
                + " held-out net gains or failure "
                + str(info)
                + ". Best surviving anonymous signal "
                + str(best["channel"])
                + " had gains "
                + str([r["net"] for r in best["valid"]])
                + "."
            )
            stages.append(dict(proposal=info, channel=best["channel"], src=best["src"]))
            print(key, feedback, flush=True)
        if min(z["net"] for z in best["valid"]) <= 0:
            best = None
        record[str(off)] = dict(history=stages, base=base, choice=best)
    put(HERE / "generation.json", book)
    put(HERE / "policy.json", record)


if __name__ == "__main__":
    learn(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
