"""Post-study local adjudication. Compare memo and shortcut on actual cost vectors."""

from .rejoin.blind import *


def receipts(c):
    updates = 3 * c["n"]
    reduced = updates - c["frozen_avoid"] + c["frozen_stop"]
    return dict(
        replay=[c["replay_wrong"], c["replay_calls"], updates],
        memo=[c["memo_wrong"], c["memo_calls"], updates],
        learned=[c["learned_wrong"], c["learned_calls"], reduced],
        both=[c["both_wrong"], c["both_calls"], reduced],
    )


def test_ballot(fn, jobs):
    pairs = Counter()
    for t in jobs:
        for a, b in product(t, t):
            yes = decide(fn, [t[a], t[b]])
            rev = decide(fn, [t[b], t[a]])
            pairs.update(
                trials=1,
                accepted=int(yes),
                dual=int(yes and rev),
                same=int(yes and t[a] == t[b]),
                worse=int(
                    yes and all(x >= y for x, y in zip(t[a], t[b])) and t[a] != t[b]
                ),
            )
    return pairs


def rate(live=False):
    data = read(HOME.parent / "review34.json")
    by_tag = list(data["domains"].values())
    training = [receipts(r["queries"]) for r in by_tag]
    # A second intervention type was never in the feedback shown to these judges.
    testset = [receipts(r["individual"]["chosen"]) for r in by_tag]
    joint = receipts(data["combined"]["queries"])
    book = {} if live else read(HOME.parent / "judges34.json")
    review = {}
    for i in range(5):
        k = "cost" + str(i)
        evidence = [v["feedback"] for v in review.values()]
        prompt = (
            "Write only one short Python function def replace(a,b): that returns a bool whether to replace verifier b by verifier a. a and b are two lists, each [wrong answers,objective calls,internal updates] as integer counts on the same batch. Costs may not be interchangeable. Design your own adoption rule. Real receipts: "
            + str(training[i % len(training)])
            + ". Previous comparisons of real code, including swapped comparisons: "
            + str(evidence[-2:])
            + ". dual means accepted both directions. No division, floats, helper functions, imports or constants tied to data. Use comparisons and logic."
        )
        txt = request(
            LIVE if live else None, book, k, prompt, 87141 + i, 173, 0.17 + 0.14 * i
        )
        try:
            fn = decode(txt, "replace")
            obs = test_ballot(fn, training)
            row = dict(
                feedback=obs,
                held=test_ballot(fn, testset),
                verdicts={
                    a + "_over_" + b: decide(fn, [joint[a], joint[b]])
                    for a, b in [
                        ("learned", "replay"),
                        ("memo", "learned"),
                        ("learned", "memo"),
                        ("both", "memo"),
                        ("both", "replay"),
                    ]
                },
            )
        except Exception as e:
            row = dict(feedback=dict(error=type(e).__name__ + " " + str(e)[:50]))
        review[k] = row
        print(k, row, flush=True)
    put(HOME.parent / "judges34.json", book)
    put(HOME.parent / "ballots34.json", dict(joint=joint, review=review))


if __name__ == "__main__":
    rate(len(sys.argv) > 1)
