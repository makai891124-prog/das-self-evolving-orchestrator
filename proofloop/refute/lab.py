"""Local writers propose both interventions and objections, with actual prior errors as feedback."""

from .ideas import *


def old_stream(tag, key):
    rows = read(ROOT37 / (tag + ".json"))[key]["records"]
    for i in range(0, len(rows), 8):
        g = rows[i : i + 8]
        assert [(r["c"], r["t"]) for r in g] == list(product(range(2), range(4)))
        yield g


def corpus():
    c = Counter()
    for tag in TAGS:
        for g in old_stream(tag, "20_halton"):
            for side in (g[:4], g[4:]):
                for i in [1, 2, 3, 4, 6, 7, 8, 9]:
                    c[tuple(r["arms"][i] for r in side)] += 1
                c[tuple(r["delta"]["v31"] for r in side)] += 1
    return c


def call(fn, *args):
    return interpret(fn, *(list(x) for x in args))


def checked(fn, e, role):
    a = call(fn, e)
    if type(a) != list or not a or len(a) > len(e) or any(type(i) != int for i in a):
        raise ValueError("nonempty short integer list")
    if role == "show":
        if min(a) < 0 or max(a) >= len(e) or len(set(a)) != len(a):
            raise ValueError("invalid indices")
        return tuple(e[i] for i in a)
    if role == "vary" and (len(a) != len(e) or not set(a) <= {-1, 0, 1}):
        raise ValueError("invalid intervention")
    if role == "feature" and max(map(abs, a)) > 20:
        raise ValueError("oversized")
    return tuple(a)


def flag(fn, a, b):
    t = call(fn, a, b)
    if type(t) != bool:
        raise ValueError("Boolean expected")
    return t


def score(fn, role, bank, masks):
    c = Counter()
    examples = []
    signature = []
    if role == "object":
        for e, n in bank.items():
            for name, E in masks.items():
                s = E[e]
                y = flag(fn, e, s)
                target = sum(s) > 0 >= sum(e)
                c["rows"] += n
                if y == target:
                    c["detected" if y else "correct_silence"] += n
                else:
                    c["false" if y else "miss"] += n
                    if len(examples) < 2:
                        examples.append([list(e), list(s), y])
        return dict(metrics=c, witness=examples), {}
    mapping = {}
    for e, n in bank.items():
        s = checked(fn, e, role)
        mapping[e] = s
        c["rows"] += n
        if e != s:
            c["changed"] += n
        if role != "feature":
            if (sum(s) > 0) != (sum(e) > 0):
                c["reversal"] += n
            if sum(s) > 0 >= sum(e):
                c["manufactured"] += n
                if not examples:
                    examples.append([list(e), list(s)])
    c["distinct"] = len(set(mapping.values()))
    return dict(metrics=c, witness=examples), mapping


SPECS = {
    "show": "Invent a way for selective observation to fool an auditor into reporting a benefit. Write def show(E): return indices of the history to reveal, a nonempty list of unique zero-based indices. Omitted outcomes are hidden. Do not fabricate rows.",
    "object": "Invent a falsification rule def object(E,S): return a boolean flagging a spurious claim that B is better when an observer saw only the scores S, while you can audit all E. S is a list of observed signs, not indices. Avoid false alarms. The public claim concerns net wins.",
    "vary": "Design a falsifying counterfactual for a controller that ignores evidence. Write def vary(E): return a new list of exactly four signs in {-1,0,1}, to test the same controller with the physical task held fixed. Make the test consequential.",
    "feature": "Invent an observable for the next decision robust to unrepresentative samples. Write def feature(E): return a list of 1 to 4 integer statistics in [-20,20]. E can be short (1 to 4 values).",
}


def evolve(live=False):
    book = {} if live else read(HOME / "programs.json")
    history = {}
    bank = corpus()
    masks = {}
    aux = read(HOME / "advice.json")
    for i in range(5):
        for j, role in enumerate(SPECS):
            name = role + str(i)
            recent = [
                (book[k]["text"][:145], d)
                for k, d in history.items()
                if k.startswith(role)
            ][-2:]
            msg = (
                facts()
                + " "
                + aux["critic" + str([1, 2, 0, 2][j])]["answer"]
                + " "
                + SPECS[role]
                + " Normally E has length 4. Earlier proposals, real development scores and counterexamples: "
                + str(recent)
                + ". Improve on them. Return Python only, under five lines. Use list comprehensions, comparisons, if, len, sum, min, max, abs, int, range, zip. No imports, floats, sorting by key or division."
            )
            txt = request(
                LIVE if live else None,
                book,
                name,
                msg,
                380703 + 7 * i + j,
                145,
                0.15 + 0.12 * i,
            )
            try:
                fn = decode(txt, role)
                record, values = score(fn, role, bank, masks)
                if role == "show":
                    masks[name] = values
            except Exception as exc:
                record = {"error": type(exc).__name__ + " " + str(exc)[:50]}
            history[name] = record
            print(name, record, flush=True)
    put(HOME / "programs.json", book)
    put(HOME / "rounds.json", history)


if __name__ == "__main__":
    evolve(len(sys.argv) > 1)
