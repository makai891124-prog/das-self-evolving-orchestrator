"""Try permutations of the model's comparison programs and reuse its first reviewers.

The outer test of dominance and the one-error interventions are human supplied.
Only the action panel enters selection. Evaluate history-only receipts after selection.
"""

from .rating34 import *
from .account33 import total


def cost_rows(results):
    return [
        (
            c["n"],
            {
                k: row + [c["frozen_stop"] if k in ("both", "learned") else 0]
                for k, row in receipts(c).items()
            },
        )
        for c in results
    ]


def search(training, held):
    programs = {}
    known = set()
    for book in ["judges34", "retry34"]:
        for k, src in read(HOME.parent / (book + ".json")).items():
            f = decode(src["text"], "replace")
            if ast.dump(f) not in known:
                programs[k] = f
            known.add(ast.dump(f))
    reviewers = {k: v for k, (role, v) in first().items() if role == "review"}

    @lru_cache(None)
    def accept(k, inv, swap, g, n, a, b):
        args = [a[:3], b[:3]]
        if inv:
            args.reverse()
        if swap:
            args = [[x[0], x[2], x[1]] for x in args]
        if not decide(programs[k], args):
            return False
        if not g:
            return True
        # Use each conditional resource separately as the saving counter.
        stops = a[3]
        return decide(reviewers[g], [n, stops, a[0], b[1 + swap] - a[1 + swap]])

    def audit(rule, jobs):
        z = Counter()
        for n, p in jobs:
            for a, b in product(map(tuple, p.values()), repeat=2):
                ok = accept(*rule, n, a, b)
                rev = accept(*rule, n, b, a)
                broken = (b[0] + 1, *a[1:])
                less = a[:3] != b[:3] and all(x <= y for x, y in zip(a[:3], b[:3]))
                z.update(
                    pairs=1,
                    accepts=int(ok),
                    bad=int(ok and all(x >= y for x, y in zip(a[:3], b[:3]))),
                    both=int(ok and rev),
                    fault=int(accept(*rule, n, broken, b)),
                    improvements=int(less),
                    found=int(less and ok),
                )
        return z

    def rank(t):
        r, v = t
        return (
            v["bad"] + v["both"] + v["fault"],
            -v["found"],
            v["accepts"],
            sum(bool(q) for q in r[1:]),
        )

    choices = list(product(programs, [False, True], [False, True], ["", *reviewers]))
    tested = [(r, audit(r, training)) for r in choices]
    winner, z = min(tested, key=rank)
    report = dict(tried=len(tested), rule=winner, train=z, held=audit(winner, held))
    for name, jobs in [("actions", training), ("history", held)]:
        data = total([t for n, t in jobs])
        n = sum(q for q, _ in jobs)
        report[name] = [
            a + " over " + b
            for a, b in product(data, repeat=2)
            if accept(*winner, n, tuple(data[a]), tuple(data[b]))
        ]
    return report


def run():
    d = read(HOME.parent / "review34.json")["domains"]
    result = search(
        cost_rows([v["queries"] for v in d.values()]),
        cost_rows([v["individual"]["chosen"] for v in d.values()]),
    )
    print(result)
    put(HOME.parent / "orientation34.json", result)


if __name__ == "__main__":
    run()
