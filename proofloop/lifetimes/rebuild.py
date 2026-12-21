"""Detect behavior collapse and evolve new writers, plus independent critics."""

from .lab import *


def explain(baseline, book, rows):
    valid = [v for v in baseline["candidates"].values() if "error" not in v]
    f = decode(book[baseline["leader"]]["text"], "step")
    history = Counter()
    for row in rows:
        paid, _ = start(row[3], row[4], row[5])
        mem = []
        for t, (y, x) in enumerate(paid):
            mem, q, _ = step(f, rankvec(x), scalar(y), t, mem)
            history.update(
                steps=1, empty=int(mem == []), repeat=int(rankvec(x) == rankvec(q))
            )
    return dict(
        valid=len(valid), unique=len({r["signature"] for r in valid}), **history
    )


def dormant(r):
    return r["scores"]["bits"][-1] == 0 and r["scores"]["bbob"][-1] == 0


def rebuild(cache, gpu=None):
    if gpu:
        gpu.mkdir(parents=True, exist_ok=True)
    book = read(HOME / "model.json")
    saved = {} if gpu else read(HOME / "retry.json")
    initial = read(HOME / "cycles.json")
    rows = train(cache)
    refs = references([r[:-1] for r in rows])
    audit = explain(initial, book, rows)
    old = book[initial["leader"]]["text"]
    print("stagnation", audit, flush=True)
    if audit["unique"] >= audit["valid"]:
        raise ValueError("no collapse")
    history = {}
    review = {}
    champions = []
    leaders = []
    failure = (
        "Replay diagnostics "
        + str(audit)
        + ". Empty is empty state, repeat means returned the input. Repeating observations wastes budget. A query must change signs to be novel on binary problems. Do not copy the previous failed solution."
    )
    feedback = failure
    contract = """Output ONLY def step(x,y,t,m): in plain Python. At EACH sample x is a LIST of d=len(x) coordinates (integers -1000..1000), y is its ONE integer reward (higher better, often all negative). Time t goes from 0 through 17. Return (updated_memory, next_point). Memory m starts [] and only your returned value survives between calls. Design it yourself. Nested lists and ints allowed. Max memory 6*d+56 numbers. next_point must ALWAYS be a LIST of len(x) integers within +/-1000. The first 14 samples t=0..13 are paid, you must update memory during them. Your next_point at t=13,14,15,16 is actually evaluated. Only four chances to improve on the maximum reward. Binary tasks depend only on signs. No imports or floats. No methods, functions, keyword arguments or randomness. Use plain lists, if and integer arithmetic. Up to 16 lines. """
    critic = """Write ONLY def suspect(X,Y): returning True for suspect memory or search behavior and False otherwise. Invent a falsifiable rule predicting poor future performance using ONLY an observed prefix including one proposed move. X is a list of 15 coordinate lists. Y is a list of their 15 integer rewards, higher better. Last element is the first chosen action. Predict whether retaining the optimizer will end up worse than an alternative. No imports, no helper functions, no lambda, no methods. Keep short. """
    for it in range(5):
        keys = []
        for j, aim in enumerate(
            [
                "Discover how to retain valuable points. Explore one coordinate at a time for binary tasks.",
                "Seek an original optimization rule using comparisons and local variation.",
                "Construct a different memory that can forget bad feedback and beat the prior leader.",
            ]
        ):
            k = f"r{it}{j}"
            txt = request(
                gpu,
                saved,
                k,
                contract + aim + " " + feedback,
                30500 + it * 10 + j,
                430,
                [0.21, 0.44, 0.68][j],
            )
            v = grade(txt, rows, refs)
            history[k] = v
            keys.append(k)
            print(k, v, flush=True)
        live = [k for k, v in history.items() if "error" not in v and not dormant(v)]

        def quality(k):
            v = history[k]
            return (
                -v["scores"]["bits"][0],
                -v["minimum"],
                -v["average"],
                -v["scores"]["bits"][-1],
                v["peak"],
                k,
            )

        lead = min(live, key=quality) if live else None
        champions.append(lead)

        def brief(k):
            return {n: v for n, v in history[k].items() if n != "signature"}

        feedback = (
            failure
            + " Previous results (net wins over near, far, baseline, unique actions) "
            + str([brief(k) for k in keys])
        )
        if lead:
            feedback += " Current strongest writer: " + saved[lead]["text"][:1024]
        c = "j" + str(it)
        text = request(
            gpu,
            saved,
            c,
            critic
            + " Prior failures and proposals: "
            + feedback[:1700]
            + " Avoid duplicate rules "
            + str([v["text"][:200] for k, v in saved.items() if k.startswith("j")])[
                -610:
            ],
            30700 + it,
            315,
            0.23 + 0.11 * it,
        )
        try:
            judge = decode(text, "suspect")
            checks = []
            for r in rows:
                paid, _ = start(r[3], r[4], r[5])
                v = interpret(
                    judge,
                    [rankvec(x) for y, x in paid + [paid[-1]]],
                    [scalar(y) for y, x in paid + [paid[-1]]],
                )
                if type(v) != bool:
                    raise ValueError("predicate")
                checks.append(v)
            review[c] = dict(repeated=sum(checks), total=len(rows))
        except Exception as e:
            review[c] = dict(error=type(e).__name__ + " " + str(e)[:72])
        print(c, review[c], lead, flush=True)
    put(HOME / "retry.json", saved)
    put(
        HOME / "learning.json",
        dict(candidates=history, leaders=champions, judges=review, audit=audit),
    )


if __name__ == "__main__":
    rebuild(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
