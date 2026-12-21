"""Secondary proposals only see summaries of the unlabelled forks."""

from .lab import *


def action(f, x):
    a = interpret(f, *x)
    if type(a) != int or a not in (0, 1, 2, 3):
        raise ValueError("action ID required")
    return a


def accepts(fn, sample):
    r = interpret(fn, sample)
    if type(r) != bool:
        raise ValueError("boolean needed")
    return r


def payoffs(data, acts):
    panels = [Counter(), Counter()]
    for r, a in zip(data, acts, strict=True):
        v = r["outcomes"][0][0]
        panels[r["regime"]][diff(v[a], v[incumbent(tuple(r["x"]))])] += 1
    return [[q[1], q[-1], q[0]] for q in panels]


def propose(cache, live=False):
    data = read(cache / "training33.json")
    actual = [r for r in data if r["real"]]
    first = next(iter(drafts()[0]))
    unique = [r for r in data if r["edit"] == first]
    log = {}
    book = {} if live else read(ROOT / "proposals.json")
    advice = read(ROOT / "advice.json")
    proposals = [payoffs(unique, [a] * len(unique)) for a in range(4)]
    for i in range(5):
        for j, (role, instruction) in enumerate(
            [
                (
                    "key",
                    "def key(X,Y,u,s): return an integer summary of the memory for judging whether a substitution leaves future consequences unchanged. Make the key compress many records without hiding future conflicts. You design the observable.",
                ),
                (
                    "choose",
                    "def choose(X,Y,u,s): choose an action to get the best score. Return one integer: 0 forget, 1 reuse point and score, 2 pay to check the old point, 3 local search. Invent your rule.",
                ),
                (
                    "admit",
                    "def admit(z): z is a list of two lists, each [wins, losses, ties] against the fixed incumbent on matched cost. One list for stable tasks and one after changes. Return a boolean deciding whether the policy is an improvement. You design the validation principle. Use no constants specific to this sample.",
                ),
            ]
        ):
            name = f"{role}{i}"
            recent = [v["results"] for k, v in log.items() if k.startswith(role)]
            context = (
                SPEC
                if role != "admit"
                else " Current candidate outcomes " + str(proposals[-4:])
            )
            prompt = (
                "Write only Python "
                + instruction
                + " "
                + context
                + " Previous experiment totals "
                + str(describe(actual))
                + " "
                + advice["critic" + str([0, 3, 2][j])]["answer"]
                + " Earlier results "
                + str(recent[-2:])
                + " No imports, floats, /, randomness or keyword calls. Do not repeat earlier results. Keep function name unchanged."
            )
            txt = request(
                LIVE if live else None,
                book,
                name,
                prompt,
                82810 + 3 * i + j,
                221,
                0.14 + 0.13 * i,
            )
            try:
                f = decode(txt, role)
                if role == "key":
                    matches = [
                        r
                        for r in actual
                        if signature(f, r["x"]) == signature(f, r["y"])
                    ]
                    res = dict(
                        matched=len(matches),
                        falsified=sum(not all(r["same"]) for r in matches),
                        conflicts=sum(
                            any(v["incompatible"] for v in r["choices"])
                            for r in matches
                        ),
                    )
                elif role == "choose":
                    a = [action(f, r["x"]) for r in unique]
                    q = payoffs(unique, a)
                    proposals.append(q)
                    res = dict(usage=dict(Counter(a)), comparison=q)
                else:
                    verdicts = [accepts(f, q) for q in proposals]
                    res = dict(accept=verdicts, observed=len(proposals))
            except Exception as e:
                res = dict(error=type(e).__name__ + " " + str(e)[:54])
            log[name] = dict(role=role, results=res)
            print(name, res, flush=True)
    put(ROOT / "proposals.json", book)
    put(ROOT / "revisions.json", log)


if __name__ == "__main__":
    propose(Path(sys.argv[1]), len(sys.argv) > 2)
