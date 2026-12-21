"""Generate operations and acceptance tests with and without a feedback channel."""

from .ask import *
import ast
from time import perf_counter_ns


def apply_edit(fn, q, u, v):
    x = rankvec(q)
    if fn is None:
        return q
    if fn == "legacy":
        return b35.perturb("change4", q, 3)
    z = interpret(fn, x, rankvec(u), rankvec(v))
    if type(z) != list or len(z) != len(q) or any(type(a) != int for a in z):
        raise ValueError("integer vector required")
    return [max(-1000, min(1000, t)) / 200 for t in z]


def run(f, r, p, a, fn=None, defer=False):
    # The writer sees only paid observations. One intervention slot.
    task = r[3]
    paid = start(task, r[4], r[5])[0]
    state = p if a == 1 else []
    info = None
    for t in range(17):
        loss, x = paid[t]
        state, q, _ = step(f, rankvec(x), v34.scalar(loss), t, state)
        if t < 13:
            continue
        if t == 13 and a == 2:
            q = [z / 200 for z in p[0]]
        if t == 13 + int(defer):
            u = min(paid, key=lambda pair: pair[0])[1]
            q = apply_edit(fn, q, u, x)
        y, z = task.buy(q)
        if t == 13:
            info = outcome(paid, y, z)
        paid.append((y, z))
    return task.finish(paid), info


def outcome(paid, y, z):
    scores = [a for a, b in paid]
    return (
        sum(y < a for a in scores),
        sum(y == a for a in scores),
        int(y < min(scores)),
        int(y == min(scores)),
        sum(v != w for v, w in zip(z, paid[-1][1])).bit_length(),
    )


def development(cache):
    f = policies()[0]
    for tag in TAGS:
        for i, (name, u, h, series, _) in enumerate(source(tag, 12, False, cache)):
            if i % (4 if tag in ("bbob", "bits") else 1):
                continue
            p = play(f, h, None, 0, False)[0]
            for g in series:
                r = g[0]
                a = v34.plan(v34.prefix(r, p))["v31"]
                ref = run(f, r, p, a)[0]
                if ref != apply(f, r, p, a, "stay"):
                    raise ValueError("reference")
                yield tag, (f, r, p, a), ref


def score(fn, samples):
    by = {t: [[], []] for t in TAGS}
    for t, args, ref in samples:
        for j in [0, 1]:
            y = run(*args, fn, bool(j))[0]
            by[t][j].append(diff(y, ref))
    return {t: [v34.old.count(a) for a in pair] for t, pair in by.items()}


def accept(fn, A, B):
    ans = interpret(fn, A, B)
    if type(ans) != bool:
        raise ValueError("boolean needed")
    return ans


def fit(cache, live=False):
    prompts = read(ROOT37 / "advice.json")
    book = {} if live else read(ROOT37 / "ideas.json")
    rows = list(development(cache))
    log = {}
    for i in range(6):
        for role in ["closed", "open", "keep"]:
            k = role + str(i)
            old = [
                (book[n]["text"][:175], v)
                for n, v in log.items()
                if n.startswith("closed")
            ][-2:]
            if role == "keep":
                spec = (
                    "def keep(W,L): invent a boolean criterion for retaining an action when W and L are win counts and loss counts respectively vs the fixed reference across task groups. Equal length flat integer lists. Address negative transfer and vacuity. "
                    + prompts["critic2"]["answer"][:200]
                )
                info = " Previous outcomes " + str(
                    [v for n, v in log.items() if n.startswith("keep")][-2:]
                )
            else:
                spec = (
                    "def move(q,u,v): invent a vector action for this optimizer. q is the baseline query, u is the best paid point, v the most recent paid point, all lists of integers in [-1000,1000]. Return a new list of the same length, caller clips values. Find better optima and transfer. "
                    + prompts["critic0"]["answer"][:220]
                )
                info = (
                    ""
                    if role == "open" or not old
                    else " Earlier proposals and paired outcomes per domain, [immediate,delayed] with [wins,losses,ties]: "
                    + str(old)
                    + ". Propose a distinct improvement driven by the failures."
                )
            msg = (
                facts()
                + " Write Python only "
                + spec
                + info
                + " Keep under 5 lines. Use list comprehensions, integer arithmetic, comparisons, len, range, min, max, abs, sum. No imports, float, division, powers, or randomness."
            )
            src = request(
                LIVE37 if live else None,
                book,
                k,
                msg,
                370111 + 2 * i + int(role == "keep"),
                151,
                0.16 + i * 0.12,
            )
            try:
                if role == "keep":
                    obj = decode(src, "keep")
                    stats = [
                        ([0] * 4, [0] * 4),
                        ([1] * 4, [0] * 4),
                        ([12, 0, 0, 0], [0, 3, 3, 3]),
                        ([1, 1, 1, 1], [2, 2, 2, 2]),
                    ]
                    answer = [accept(obj, a, b) for a, b in stats]
                else:
                    answer = score(decode(src, "move"), rows)
            except Exception as e:
                answer = dict(error=type(e).__name__ + " " + str(e)[:62])
            log[k] = answer
            print(k, answer, flush=True)
    put(ROOT37 / "ideas.json", book)
    put(ROOT37 / "cycles.json", log)


if __name__ == "__main__":
    fit(Path(sys.argv[1]), len(sys.argv) > 2)
