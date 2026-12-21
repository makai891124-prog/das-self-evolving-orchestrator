"""A learned challenge, a learned invariant and self-repair of a generated composition."""

from .factor import *


def pair(book, k):
    return decode(book[k[:3]]["text"], "retain"), decode(book[k[3:]]["text"], "act")


def observe(f, w, a, X, Y):
    m = []
    original = []
    traces = []
    for i, (x, y) in enumerate(zip(X, Y)):
        original, v = interpret(w, x, y, original)
        goal = interpret(a, v, i)
        m, q = interpret(f, x, y, i, m)
        bound(m, len(x))
        traces.append((X[: i + 1], Y[: i + 1], m, q, original, goal))
    return traces


def metrics(traces, judge):
    confusion = Counter()
    for X, Y, m, q, original, goal in traces:
        correct = m == original
        ok = interpret(judge, X, Y, m)
        if type(ok) != bool:
            raise ValueError("nonboolean test")
        confusion[
            (
                "accept_bad"
                if ok and not correct
                else "reject_good" if correct and not ok else "pass" if ok else "caught"
            )
        ] += 1
    return dict(confusion)


def fixture(gen):
    X, Y = interpret(gen)
    if (
        not 1 <= len(X) <= 8
        or not 1 <= len(X[0]) <= 10
        or len(X) != len(Y)
        or not all(len(x) == len(X[0]) for x in X)
    ):
        raise ValueError("test shape")
    if not all(type(n) == int and abs(n) <= 1000 for r in X for n in r) or not all(
        type(n) == int for n in Y
    ):
        raise ValueError("integer domain")
    return X, Y


def feedback(cache, gpu=None):
    if gpu:
        gpu.mkdir(parents=True, exist_ok=True)
    book = read(HOME / "parts.json")
    answers = {} if gpu else read(HOME / "self.json")
    data = read(HOME / "programs.json")
    leader = data["leader"][-1]
    w, a = pair(book, leader)
    src = data["programs"][leader]
    initial = decode(src, "step")
    examples = []
    for x, y in [
        ([[3, -2], [1, 4], [-2, 4]], [-4, -8, -3]),
        ([[0, 0], [1, 2]], [-3, 0]),
    ]:
        examples += observe(initial, w, a, x, y)
    message = (
        "Combined:\n"
        + src
        + "\nRecords are (lists, scores, observed_state, action, state_by_separate_calls, action_by_separate_calls): "
        + str(examples[:2])
    )
    rows = train(cache)
    suite = []
    for row in rows:
        paid = start(row[3], row[4], row[5])[0]
        X, Y = [rankvec(x) for y, x in paid], [scalar(y) for y, x in paid]
        suite.append((X, Y))
    records = {}
    generated = []
    fixtures = []
    patches = {}
    for i in range(3):
        commands = [
            (
                "case",
                "Design a short input to FALSIFY agreement of these two implementations. Output only one Python function def case(): returning (X,Y), a concrete nonempty list of 1 to 8 flat integer vectors of equal length 1..10 with entries -1000..1000, and their matching list of integer scores. Try to change the actual action, not just latent state.",
            ),
            (
                "test",
                "Invent an independent consistency oracle. Write ONLY def valid(X,Y,m): returning True if the last internal state m is consistent with all observations X (list of lists) and scores Y up to now. Higher is better, ties possible. No imports, lambdas or keyword arguments. Max 8 lines.",
            ),
            (
                "fix",
                "Repair the ACT function so that using its body inline during state updates will preserve agreement for BOTH state and returned action, with the original separated modules. Return ONLY def act(v,t): v is a flat list of integers, t is a nonnegative integer. The original was: "
                + book[leader[3:]]["text"]
                + " No imports. No methods. Use less than 8 lines.",
            ),
        ]
        tags = []
        for prefix, cmd in commands:
            key = prefix + str(i)
            tags.append(key)
            raw = request(
                gpu,
                answers,
                key,
                cmd
                + " Evidence: "
                + message
                + " Recent attempts: "
                + str(records)[-580:],
                31500 + 10 * i + len(tags),
                242,
                0.14 + 0.16 * i,
            )
            try:
                if prefix == "case":
                    X, Y = fixture(decode(raw, "case"))
                    t = observe(initial, w, a, X, Y)
                    records[key] = dict(
                        state=sum(m != o for _, _, m, q, o, g in t),
                        action=sum(q != g for _, _, m, q, o, g in t),
                    )
                    fixtures.append((X, Y))
                elif prefix == "fix":
                    text = combine(book[leader[:3]]["text"], raw)
                    f = decode(text, "step")
                    tr = [
                        item
                        for X, Y in suite + fixtures
                        for item in observe(f, w, a, X, Y)
                    ]
                    records[key] = dict(
                        state=sum(m != o for _, _, m, q, o, g in tr),
                        action=sum(q != g for _, _, m, q, o, g in tr),
                    )
                    if not any(records[key].values()):
                        patches[key] = text
                else:
                    j = decode(raw, "valid")
                    records[key] = metrics(
                        examples
                        + [(X, Y, o, g, o, g) for X, Y, m, q, o, g in examples],
                        j,
                    )
                    generated.append(key)
            except Exception as e:
                records[key] = dict(error=type(e).__name__ + " " + str(e)[:64])
            print(key, records[key], flush=True)
    candidates = {"initial": src, **patches}
    scan = {}
    for key, text in candidates.items():
        traces = [
            item
            for X, Y in suite + fixtures
            for item in observe(decode(text, "step"), w, a, X, Y)
        ]
        scan[key] = dict(
            total=len(traces),
            state=sum(m != o for _, _, m, q, o, g in traces),
            action=sum(q != g for _, _, m, q, o, g in traces),
            judges={},
        )
        for title in generated:
            try:
                scan[key]["judges"][title] = metrics(
                    traces, decode(answers[title]["text"], "valid")
                )
            except Exception as e:
                scan[key]["judges"][title] = dict(error=type(e).__name__)
    ok = [k for k, v in scan.items() if not v["action"] and not v["state"]]
    best = min(ok, key=lambda k: (len(candidates[k]), k)) if ok else None
    print(best, scan, flush=True)
    put(HOME / "self.json", answers)
    put(
        HOME / "correction.json",
        dict(
            leader=leader,
            attempts=records,
            selected=best,
            results=scan,
            sources=candidates,
        ),
    )


if __name__ == "__main__":
    feedback(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
