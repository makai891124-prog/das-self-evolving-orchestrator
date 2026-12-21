"""Acquire open-loop interventions and rival notions of interchangeable histories."""

from .records import *


def sample(cache):
    f = policies()[0]
    for tag in TAGS:
        for n, (name, u, h, groups, extra) in enumerate(
            v34.fresh(tag, 0, False, cache)
        ):
            if n % 2:
                continue
            p = play(f, h, None, 0, True)[0]
            for j, k, r, a, b, pin in boundaries(f, p, groups[0], groups[1][1]):
                seq = list(cases(a, b))
                if not seq:
                    continue
                pos, x, y = seq[0]
                yield r, pos, x, y, a, b
                break


def change(fn, q, left):
    z = interpret(fn, rankvec(q), left)
    if type(z) != list or len(z) != len(q) or not all(type(x) == int for x in z):
        raise ValueError("integer list of equal length")
    return [max(-1000, min(1000, x)) / 200 for x in z]


def future(f, task, pos, x, intervention=None):
    task.reset()
    q = x.proposal
    m = [x.point, x.ceiling]
    profile = []
    for j in range(pos + 1, 4):
        if j == pos + 1 and intervention is not None:
            q = change(intervention, q, 4 - j)
        y, z = task.buy(q)
        profile.append(-y)
        m, q = advance(f, 14 + j, m, -y, z)
    return max([x.paid] + profile), profile


def equal(fn, a, b):
    z = order(a + b)
    val = interpret(fn, z[: len(a)], z[len(a) :])
    if type(val) != bool:
        raise ValueError("boolean required")
    return val


def grade(fn, z):
    q = interpret(fn, *z)
    if type(q) != bool:
        raise ValueError("boolean required")
    return q


def forge(cache, live=False):
    book = {} if live else read(ROOT / "programs.json")
    advice = read(ROOT / "advice.json")
    f = policies()[0]
    games = list(sample(cache))
    endings = [
        ([a["states"][-1].paid], [b["states"][-1].paid]) for r, j, x, y, a, b in games
    ]
    log = {}
    votes = []
    for gen in range(5):
        for j, (role, task) in enumerate(
            [
                (
                    "change",
                    "def change(q,left): Invent a new experimental action to expose errors of treating two different histories as interchangeable. q is the proposed query as a flat list of integers [-1000,1000]. left is 1 to 3 remaining steps. Return a modified list, same length, caller clips the elements. The same function is applied separately in each execution. Your goal is to turn apparent ties into unequal final scores.",
                ),
                (
                    "equal",
                    "def equal(A,B): Invent a boolean definition of interchangeable future capability given only experimental outcomes. A and B are lists of terminal high scores under several possible future actions in identical order. Scores are jointly ranked integers, higher better. Choose your own notion. Return True if interchangeable. It will be challenged by hiding the last experiment.",
                ),
                (
                    "grade",
                    "def grade(trials,wrong,calls,reference): Design a Boolean standard for adopting a verifier. trials is the number of pairs, wrong is the number incorrectly claimed equal, calls is new total objective calls and reference is a simple cache's total calls. Invent a useful criterion. Return True to adopt.",
                ),
            ]
        ):
            name = role + str(gen)
            older = [v["result"] for v in log.values() if v["role"] == role]
            msg = (
                "Write only Python "
                + task
                + " "
                + advice["critic" + str([2, 0, 3][j])]["answer"]
                + " Previous experimental reports "
                + str(older[-2:])
                + " Try a different mechanism, at most five lines. Keep signature. Use integer arithmetic, abs, len, sum, min, max, comparisons, if, for, range. No imports, float or division or random module."
            )
            src = request(
                LIVE if live else None,
                book,
                name,
                msg,
                89111 + 3 * gen + j,
                170,
                0.21 + 0.11 * gen,
            )
            try:
                fn = decode(src, role)
                if role == "change":
                    new = [
                        (future(f, r[3], i, x, fn)[0], future(f, r[3], i, y, fn)[0])
                        for r, i, x, y, a, b in games
                    ]
                    result = dict(
                        tests=len(games),
                        breaks=sum(
                            a[0] == b[0] and s != t
                            for (a, b), (s, t) in zip(endings, new)
                        ),
                        different=sum(s != t for s, t in new),
                    )
                    for (a, b), (s, t) in zip(endings, new):
                        a.append(s)
                        b.append(t)
                elif role == "equal":
                    tests = [
                        (equal(fn, a[:-1], b[:-1]), a[-1] != b[-1])
                        for a, b in endings
                        if len(a) > 1
                    ]
                    result = dict(
                        trials=len(tests),
                        yes=sum(q for q, u in tests),
                        broken=sum(q and u for q, u in tests),
                    )
                    votes.append(
                        [
                            len(tests),
                            result["broken"],
                            len(tests) - result["yes"],
                            len(tests),
                        ]
                    )
                else:
                    result = dict(answers=[grade(fn, z) for z in votes])
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:65])
            log[name] = dict(role=role, result=result)
            print(name, result, flush=True)
    put(ROOT / "programs.json", book)
    put(ROOT / "cycles.json", log)


if __name__ == "__main__":
    forge(Path(sys.argv[1]), len(sys.argv) > 2)
