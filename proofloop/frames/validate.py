"""Reuse the generated measurement family as counterfactual tests of the validator itself."""

from .relate import *


def models():
    tests = read(ROOT32 / "search_results.json")
    book = read(ROOT32 / "search.json")
    b = next(
        k
        for k, x in tests.items()
        if k.startswith("map") and x.get("breaks") == 0 and not x["drift"]
    )
    g = next(
        k
        for k, x in tests.items()
        if k.startswith("foil")
        and x.get("candidate_equal") == x.get("cost_equal") == 324
        and x.get("2", 0) + x.get("3", 0) > 0
    )
    return (b, decode(book[b]["text"], "compress")), (
        g,
        decode(book[g]["text"], "foil"),
    )


def battery():
    (b, encode), (g, foil) = models()
    edits = read(ROOT32 / "code.json")
    changes = [
        decode(edits[k]["text"], "change")
        for k, v in read(ROOT32 / "rounds.json").items()
        if v["result"].get("retained_order") == 448
    ]
    for base in product((-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (1, 2), (1, 2)):
        for conv in [*changes, encode]:
            q = transform(conv, list(base[:4])) + list(base[4:])
            yield base, q, transform(foil, q)


def rate(f, cases):
    counts = Counter()
    first = {}
    for a, b, c in cases:
        try:
            x, y, z = [vote(f, t) for t in [a, b, c]]
            bad = dict(
                unit=x != y,
                rival=y != z,
                miss=a[1] > a[0] and a[4] == a[5] and not z,
                wrong=a[1] <= a[0] and a[4] <= a[5] and z,
            )
            counts["expensive_positive"] += int(a[4] < a[5] and z)
            counts["cheap_win"] += int(a[4] > a[5] and a[1] > a[0] and z)
        except Exception as e:
            bad = {type(e).__name__: True}
        for k, v in bad.items():
            if v:
                counts[k] += 1
                first.setdefault(k, c)
    return dict(
        total=len(cases),
        errors=sum(
            v for k, v in counts.items() if k not in ("expensive_positive", "cheap_win")
        ),
        counts=counts,
        witnesses=first,
    )


def refine(live=False):
    tests = list(battery())
    prior = read(ROOT32 / "search.json")
    book = {} if live else read(ROOT32 / "validator.json")
    record = {}
    champion = None
    for i in range(7):
        k = "judge2" if not i else "refine" + str(i)
        if i == 0:
            txt = prior[k]["text"]
        else:
            previous = list(record.values())[-1]
            msg = (
                "Write only Python def judge(a,b,r,s,c,d): return one boolean. A comparison goes from score a to score b. Higher better. r and s are chosen rivals. Calls change from c to d. Design a rule for claiming genuine evidence of progress under these limited observations. Costs and outcomes are separate. Avoid false claims. Rival exchange or expressing scores in another unit must not affect a claim. Only integer arithmetic, no /, floats, division, imports, indexing or examples hardcoded. Actual failure report "
                + str(previous)[:790]
            )
            txt = request(
                LIVE if live else None, book, k, msg, 75420 + i, 170, 0.16 + 0.09 * i
            )
        try:
            f = decode(txt, "judge")
            r = rate(f, tests)
        except Exception as e:
            r = dict(error=type(e).__name__ + " " + str(e)[:60])
        record[k] = dict(test=r, code=txt[:300])
        print(k, r, flush=True)
        if r.get("errors") == 0:
            if (
                not champion
                or r["counts"]["expensive_positive"]
                < record[champion]["test"]["counts"]["expensive_positive"]
            ):
                champion = k
            if not r["counts"]["expensive_positive"] and r["counts"]["cheap_win"]:
                break
    put(ROOT32 / "validator.json", book)
    put(
        ROOT32 / "assessment.json",
        dict(test_log=record, winner=champion, operators=[x for x, f in models()]),
    )


if __name__ == "__main__":
    refine(len(sys.argv) > 1)
