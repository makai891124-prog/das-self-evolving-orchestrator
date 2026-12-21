"""Generated interventions, experiment schedules, critics and routing features."""

from .ask import *
from ..behavior.keys import inspect
from time import perf_counter_ns


def replay(cache):
    expected = {tuple(r["loc"]): r for r in read(HERE / "replay.json")}
    rows = []
    for tag, batch, off in dict.fromkeys(loc[:3] for loc in expected):
        for family, u, h, groups, _ in new(tag, batch, off, cache):
            if not any(t[:5] == (tag, batch, off, family, u) for t in expected):
                continue
            f = policies()[0]
            p = play(f, h, None, 0, True)[0]
            for j, k, r, a, b, _ in boundaries(f, p, groups[0], groups[1][1]):
                loc = tuple([tag, batch, off, family, u, j, k])
                if loc in expected:
                    rows.append((expected[loc]["kind"], (f, r, *next(cases(a, b)))))
    if len(rows) != len(expected):
        raise ValueError("missing data")
    return rows


def action(fn, q, t):
    z = interpret(fn, rankvec(q), t)
    if type(z) != list or len(q) != len(z) or any(type(i) != int for i in z):
        raise ValueError("need integer vector")
    return [max(-1000, min(1000, i)) / 200 for i in z]


def program(fn, n):
    w = interpret(fn, n)
    if (
        type(w) != list
        or not 1 <= len(w) <= 8
        or any(type(t) != int or not 0 <= t <= 15 for t in w)
    ):
        raise ValueError("bad schedule")
    return w


def transform(fn, u, t, n, q):
    if u == 0:
        return q
    if u == 1:
        return action(fn, q, t)
    return perturb(list(actions())[u - 1], q, max(1, n - t))


def experiment(inputs, fn, w):
    f, r, pos, x, y = inputs
    results = []
    task = r[3]
    for s in (x, y):
        task.reset()
        m = [s.point, s.ceiling]
        q = s.proposal
        best = s.paid
        series = []
        for t, u in enumerate(w):
            q = transform(fn, u, t, 3 - pos, q)
            loss, z = task.buy(q)
            best = max(best, -loss)
            series.append(best)
            m, q = advance(f, 15 + pos + t, m, -loss, z)
        results.append(series)
    return results


def reject(fn, a, b):
    ranks = order(a + b)
    val = interpret(fn, ranks[: len(a)], ranks[len(a) :])
    if type(val) != bool:
        raise ValueError("need bool")
    return val


def signal(fn, X, Y):
    q = interpret(fn, X, Y)
    if type(q) not in (bool, int) or abs(q) > 10**8:
        raise ValueError("need bounded number")
    return int(q)


PROMPTS = {
    "alter": "def alter(q,t): Create an action that exposes hidden differences. Modify q, an integer query list in [-1000,1000], t is the zero-based time since the fork. Return a list of integers of the same length. Values clipped by caller.",
    "schedule": "def schedule(n): Design one sequence of interventions, including how long to test. n=1,2,3 is remaining duration of the original contract. You may test beyond it. Return a list of 1 to 8 integer action codes. 0=ordinary, 1=your newly written intervention, 2..15=archived edits in this order "
    + str(list(actions())[1:])
    + ".",
    "reject": "def reject(A,B): Invent a criterion to revoke an interchangeability claim. Inputs are two equal-length lists of jointly ranked running best rewards for the two branches after each step. Return boolean True to revoke. Avoid unnecessary rejections of claims about the final score.",
    "signal": "def signal(X,Y): invent a routing feature for choosing a new query edit vs no edit. X is 14 query vectors of equal dimension in [-1000,1000], Y is the 14 ranked rewards, higher is better. Return one scalar integer. No future data.",
}


def evolve(cache, live=False):
    advice = read(HERE / "advice.json")
    data = replay(cache)
    log = {}
    book = {} if live else read(HERE / "ideas.json")
    passed = set()
    for g in range(5):
        fn = None
        outcomes = []
        for j, (role, text) in enumerate(PROMPTS.items()):
            k = role + str(g)
            recent = [x for key, x in log.items() if key.startswith(role)][-2:]
            extra = ""
            if role == "schedule":
                extra = " Current action " + book["alter" + str(g)]["text"][:200]
            message = (
                facts()
                + " Return only Python "
                + text
                + extra
                + " "
                + advice["critic" + str(j)]["answer"][:280]
                + " Earlier results "
                + str(recent)
                + ". Explore something different. List comprehensions, len, sum, abs, min, max, range, comparisons, integers. No imports, keywords in calls, float, randomness or division. At most four lines."
            )
            txt = request(
                LIVE36 if live else None,
                book,
                k,
                message,
                360019 + g * 11 + j,
                158,
                0.16 + g * 0.12,
            )
            try:
                obj = decode(txt, role)
                if role == "alter":
                    moves = [
                        action(obj, row[3].proposal, t) != row[3].proposal
                        for kind, row in data
                        for t in range(3)
                    ]
                    report = dict(changed=sum(moves))
                    fn = obj
                if role == "schedule":
                    words = [program(obj, n) for n in (1, 2, 3)]
                    if fn is None and any(1 in w for w in words):
                        raise ValueError("action unavailable")
                    outcomes = [
                        experiment(row, fn, words[2 - row[2]]) for kind, row in data
                    ]
                    newids = {i for i, (a, b) in enumerate(outcomes) if a[-1] != b[-1]}
                    report = dict(
                        words=words,
                        breaks=len(newids),
                        new=len(newids - passed),
                        late=sum(data[i][0] == "late" for i in newids),
                        hidden=sum(a[-1] == b[-1] and a != b for a, b in outcomes),
                    )
                    passed.update(newids)
                if role == "reject":
                    tests = [(reject(obj, a, b), a[-1] != b[-1]) for a, b in outcomes]
                    report = dict(
                        n=len(tests),
                        false=sum(v and not u for v, u in tests),
                        miss=sum(u and not v for v, u in tests),
                    )
                if role == "signal":
                    obs = []
                    for _, (_, r, *_) in data:
                        X, Y, *_ = v34.prefix(r, [[], 0])
                        obs.append(signal(obj, X, order([-v for v in Y])))
                    report = dict(distinct=len(set(obs)))
            except Exception as e:
                report = dict(error=type(e).__name__ + " " + str(e)[:57])
            log[k] = report
            print(k, report, flush=True)
    put(HERE / "ideas.json", book)
    put(HERE / "cycles.json", log)


if __name__ == "__main__":
    evolve(Path(sys.argv[1]), len(sys.argv) > 2)
