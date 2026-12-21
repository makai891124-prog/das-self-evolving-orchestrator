"""Let the local solver propose interventions, shortcuts and review programs."""

from .engine import *


def exercises(cache):
    f = policies()[0]
    for tag in TAGS:
        for idx, (name, h, series) in enumerate(series32(tag, False, cache)):
            if idx % 2:
                continue
            prior = play(f, h, None, 0, True)[0]
            for c, group in enumerate(series):
                r = group[0]
                a = rollout(f, r, prior)
                yield tag, c, r, prior, a


def fork(fn, a):
    q = rankvec(a["queries"][0])
    X = [rankvec(x) for y, x in a["obs"][:14]]
    Y = order([-y for y, x in a["obs"][:14]])
    z = interpret(fn, X, Y, q)
    if (
        type(z) != list
        or len(z) != len(q)
        or any(type(v) != int or abs(v) > 1000 for v in z)
    ):
        raise ValueError("expected a bounded integer list matching q")
    return z


def scores(fn, a, prior):
    pay = [-y for y, x in a["obs"]] + [prior[1]]
    i, j = interpret(fn, order(pay))
    if not all(type(k) == int and -len(pay) <= k < len(pay) for k in (i, j)):
        raise ValueError("return two indices into Y")
    return pay[i], pay[j]


def run_case(f, role, fn, r, prior, a):
    if role == "fork":
        z = fork(fn, a)
        return pair(a, rollout(f, r, prior, (0, z)), role)
    s, t = scores(fn, a, prior)

    def carry(v):
        return a if v == prior[1] else rollout(f, r, [prior[0], v])

    return pair(carry(s), carry(t), role)


def decide(fn, args):
    v = interpret(fn, *args)
    if type(v) != bool:
        raise ValueError("boolean expected")
    return v


def probe(fn, rows):
    c = Counter(n=len(rows))
    for r in rows:
        for event in r["events"]:
            if decide(fn, event):
                c.update(stop=1, wrong=int(bool(r["sign"])), saved=event[2])
                break
    return [c[k] for k in ("n", "stop", "wrong", "saved")]


def describe(rows, tests):
    return dict(
        cases=len(rows),
        forks=sum(z["first"] < 4 for z in rows),
        changed=sum(bool(z["sign"]) for z in rows),
        broken={k: probe(f, rows)[2] for k, f in tests.items()},
    )


TASKS = {
    "fork": "def fork(X,Y,q): Invent an alternative action for real search. X has 14 coordinate lists, Y has their 14 integer rewards in rank order (higher better, same positions). q is the proposed 15th query, an integer list. Return a different list of the same length with each entry between -1000 and 1000. Try to challenge proposed shortcuts and improve the best reward.",
    "scores": "def scores(Y): Design a challenging pair of histories to falsify a verifier. Y contains 18 observed reward ranks in chronological order plus one historical rank as last entry, higher better. Return two integer indices into Y. The selected observations will each be used as the historical score to replay a new branch. Aim for different final rewards and for failure of existing shortcuts.",
    "stop": "def stop(A,B,left): Propose a cheap test to declare two diverged searches will finish with equal best reward. Return True to skip remaining queries and False to continue. A and B are snapshots at the same time. Each is [retained coordinate list, retained score, highest paid reward so far, next query list, latest reward]. Integer scores jointly ranked, higher better. left is remaining query count. Both branches use the same deterministic procedure. A new observation replaces the retained point on a better or tied score. Repeatedly change one coordinate of the retained point to form the next query. Choose the test yourself. Any unequal final values after stopping count as errors.",
    "review": "def review(trials,stops,errors,saved): Invent a boolean rule deciding if a shortcut deserves adoption from actual verification results. All arguments are nonnegative integer counts. trials are alternative searches, stops are early exits, errors are falsely predicted equal final rewards, saved is total queries avoided. Return True to accept. No division.",
}


def generate(cache, live=False):
    base = read(cache / "events_a.json")[::7]
    games = list(exercises(cache))
    f = policies()[0]
    examples = base[:]
    summaries = {}
    tests = {}
    challenge = []
    book = {} if live else read(HOME / "generations.json")
    advice = read(HOME / "advice.json")
    for gen in range(5):
        for j, role in enumerate(TASKS):
            name = role + str(gen)
            prev = [v["observation"] for v in summaries.values() if v["role"] == role]
            context = " Earlier observations " + str(prev[-2:])
            if role == "stop":
                context += " Counts are [trials,stops,errors,saved]."
            if role == "review":
                context += " Available results " + str(challenge)
            if role in ("scores", "fork"):
                context += " Prior shortcut proposals " + str(
                    [book[k]["text"][:225] for k in list(tests)[-2:]]
                )
            msg = (
                "Only output Python code "
                + TASKS[role]
                + " "
                + advice["critic" + str([3, 0, 1, 2][j])]["answer"]
                + context
                + " Try a different method. At most 6 lines, integer operations, indexing, min, max, len, abs, comparison, list comprehensions only. No imports, comments, randomness, division or float. Preserve the specified name."
            )
            src = request(
                LIVE if live else None,
                book,
                name,
                msg,
                85200 + gen * 4 + j,
                175,
                0.14 + 0.13 * gen,
            )
            try:
                fn = decode(src, role)
                if role in ("fork", "scores"):
                    rows = [run_case(f, role, fn, r, p, a) for tag, c, r, p, a in games]
                    res = describe(rows, tests)
                    if res["forks"]:
                        examples.extend(rows)
                elif role == "stop":
                    res = probe(fn, examples)
                    tests[name] = fn
                    challenge.append(res)
                else:
                    res = dict(ballots=[decide(fn, z) for z in challenge])
            except Exception as e:
                res = dict(error=type(e).__name__ + " " + str(e)[:60])
            summaries[name] = dict(role=role, observation=res)
            print(name, res, flush=True)
    put(HOME / "generations.json", book)
    put(HOME / "rounds.json", summaries)


if __name__ == "__main__":
    generate(Path(sys.argv[1]), len(sys.argv) > 2)
