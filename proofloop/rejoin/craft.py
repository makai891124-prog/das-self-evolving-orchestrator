"""Reuse executable subexpressions when whole programs fail. Explore one-coordinate code."""

from .repair import *


def vector(fn, q):
    # Same clipping as the archived streaming optimizer.
    if fn.name == "expand":
        z = [interpret(fn, x, i, len(q)) for i, x in enumerate(q)]
    else:
        z = interpret(fn, q)
    if type(z) != list or len(z) != len(q) or any(type(v) != int for v in z):
        raise ValueError("coordinate shape")
    return [max(-1000, min(1000, v)) for v in z]


def evaluate(fn, games, tests):
    f = policies()[0]
    rows = []
    changed = 0
    clipped = 0
    for tag, c, r, prior, a in games:
        q = rankvec(a["queries"][0])
        v = vector(fn, q)
        changed += any((x >= 0) != (y >= 0) for x, y in zip(v, q))
        b = rollout(f, r, prior, (0, v))
        rows.append(pair(a, b, fn.name))
    return dict(
        sign_changes=changed,
        distinct=sum(z["first"] < 4 for z in rows),
        wins=sum(z["sign"] == 1 for z in rows),
        losses=sum(z["sign"] == -1 for z in rows),
        wrong={k: examine(t, rows)["mistakes"] for k, t in tests.items()},
    )


def expand(cache, live=False):
    games = list(exercises(cache))[::2]
    original = read(HOME / "mutations.json")
    log = {}
    tests = {
        k: f
        for k, (role, f) in first().items()
        if role == "stop" and k in ("stop0", "stop3")
    }
    book = {} if live else read(HOME / "coordinates.json")
    for k, src in original.items():
        if k.startswith("mutate"):
            try:
                res = evaluate(decode(src["text"], "mutate"), games, tests)
            except Exception as e:
                res = dict(error=type(e).__name__ + " " + str(e)[:60])
            log[k] = res
    for i in range(6):
        key = "expand" + str(i)
        seen = [
            [(book if k in book else original)[k]["text"][:175], log[k]]
            for k in list(log)[-2:]
        ]
        msg = (
            "Write ONLY a Python function def expand(x,i,d): with a single return statement. x is one integer coordinate of the next proposed query, i its zero based position and d the number of coordinates. Design a new integer expression for one coordinate. Caller applies to each coordinate and clips to [-1000,1000]. Try to find new failure cases against the prior stop programs and win on the objective. In some new tasks only signs matter, in others small changes matter. Previous experiments "
            + str(seen)
            + " Try a different idea. Use integers, comparisons, if else expressions, +, -, *, %, // and abs. No imports, division with /, floats or comments."
        )
        src = request(
            LIVE if live else None, book, key, msg, 86410 + i, 117, 0.20 + 0.115 * i
        )
        try:
            res = evaluate(decode(src, "expand"), games, tests)
        except Exception as e:
            res = dict(error=type(e).__name__ + " " + str(e)[:60])
        log[key] = res
        print(key, res, flush=True)
    put(HOME / "coordinates.json", book)
    put(HOME / "exploration.json", log)


if __name__ == "__main__":
    expand(Path(sys.argv[1]), len(sys.argv) > 2)
