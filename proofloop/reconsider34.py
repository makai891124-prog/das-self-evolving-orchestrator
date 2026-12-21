"""Present faulty source with its own counterfactual receipts to the local author."""

from .rating34 import *


def counter(fn, training):
    for t in training:
        for left, right in product(t, t):
            x, y = t[left], t[right]
            if decide(fn, [x, y]) and all(v >= u for v, u in zip(x, y)):
                return dict(a=x, b=y, unnecessary=True)
    return None


def rerun(live=False):
    old = read(HOME.parent / "judges34.json")
    result = read(HOME.parent / "review34.json")
    jobs = [receipts(r["queries"]) for r in result["domains"].values()]
    book = {} if live else read(HOME.parent / "retry34.json")
    answers = {}
    for i, (k, v) in enumerate(old.items()):
        fn = decode(v["text"], "replace")
        conflict = counter(fn, jobs)
        report = test_ballot(fn, jobs)
        if not conflict and report["accepted"]:
            continue
        key = "reconsider" + str(i)
        message = (
            "Review your own function "
            + v["text"]
            + " When it says True, the machine discards b and uses a. Your machine paid these costs with this rule "
            + str(conflict)
            + ". In each vector the three integer entries are mistakes, objective evaluations, internal state updates. Each consumes resources or reduces accuracy. Your rule accepted "
            + str(report["worse"])
            + " unnecessary replacements on 64 comparisons. Write only a revised def replace(a,b): with one return statement in Python. Develop your own principle under scarce resources, avoid always rejecting or always accepting. Use comparisons, and, or only. Do not hardcode constants."
        )
        txt = request(
            LIVE if live else None, book, key, message, 87240 + i, 195, 0.14 + 0.16 * i
        )
        try:
            rule = decode(txt, "replace")
            feedback = test_ballot(rule, jobs)
            # Disjoint job type, same writer.
            other = [
                receipts(r["individual"]["chosen"]) for r in result["domains"].values()
            ]
            hold = test_ballot(rule, other)
            data = receipts(result["combined"]["queries"])
            decisions = {
                a + "_over_" + b: decide(rule, [data[a], data[b]])
                for a, b in [
                    ("both", "memo"),
                    ("learned", "memo"),
                    ("learned", "replay"),
                ]
            }
            # Intervene on mistakes only. No suggested answer in the prompt.
            vulnerability = sum(
                decide(rule, [[y[0] + 1, *x[1:]], y])
                for x, y in product(data.values(), repeat=2)
            )
            res = dict(
                feedback=feedback,
                held=hold,
                decisions=decisions,
                accepts_extra_error=vulnerability,
            )
        except Exception as e:
            res = dict(error=type(e).__name__ + " " + str(e)[:60])
        answers[key] = res
        print(key, res, flush=True)
    put(HOME.parent / "retry34.json", book)
    put(HOME.parent / "reconsider34.json", answers)


if __name__ == "__main__":
    rerun(len(sys.argv) > 1)
