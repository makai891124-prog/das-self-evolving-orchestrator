"""Return observed collisions and residual ties to the proposer."""

from .keys import *


@lru_cache(None)
def models(role):
    return {
        k: decode(v["text"], role)
        for k, v in read(ROOT / "programs.json").items()
        if k.startswith(role) and "error" not in read(ROOT / "cycles.json")[k]["result"]
    }


def explain(fn, rows):
    for group in rows:
        seen = {}
        for x, y, z in group:
            k = key(fn, x)
            if k in seen and seen[k][1:] != (y, z):
                old = seen[k][0]
                return "False merge. Differing (index,old,new) " + str(
                    [(i, a, b) for i, (a, b) in enumerate(zip(old, x)) if a != b][:4]
                )
            seen[k] = (x, y, z)
    return "No counterexample here. Can equivalent coordinates be represented more cheaply?"


def adapt(cache, live=False):
    book = {} if live else read(ROOT / "revisions.json")
    trials = read(ROOT / "trials.json")
    log = {}
    games = list(sample(cache))
    f = policies()[0]
    paths = [[future(f, r[3], i, s)[0] for s in (x, y)] for r, i, x, y, a, b in games]

    def split(fn):
        return [
            j
            for j, (r, i, x, y, a, b) in enumerate(games)
            if paths[j][0] == paths[j][1]
            and future(f, r[3], i, x, fn)[0] != future(f, r[3], i, y, fn)[0]
        ]

    seen = set(i for fn in models("change").values() for i in split(fn))
    data = {t: trainset(t, cache) for t in TAGS}
    for g in range(3):
        for j, (tag, (src, rows)) in enumerate(data.items()):
            k = tag + str(3 + g)
            last = tag + str(2 + g)
            prev = (book if g else read(ROOT / "keys.json"))[last]["text"]
            try:
                report = explain(decode(prev, "key"), rows)
            except Exception as e:
                report = str(e)[:80]
            msg = (
                "Write Python def key(x): only. Return the intermediate vector consumed by the expensive function, extracted from this adapter. Preserve positional information. Input is a flat list of integer coordinates scaled up by 200. Return an integer list. Adapter:\n"
                + src
                + "\nFailed key: "
                + prev[:120]
                + " trial [new hits,false hits] "
                + str(trials[last])
                + " "
                + report
                + " Use a list comprehension, comparisons, if, range, len. No imports, floats or lambda."
            )
            reply = request(
                LIVE if live else None,
                book,
                k,
                msg,
                350031 + g * 7 + j,
                120,
                0.1 + 0.18 * g,
            )
            try:
                result = assess(decode(reply, "key"), rows)
            except Exception as e:
                result = type(e).__name__ + " " + str(e)[:60]
            log[k] = trials[k] = result
            print(k, result, flush=True)
        remain = [j for j, (x, y) in enumerate(paths) if x == y and j not in seen]
        examples = [
            (
                3 - games[i][1],
                rankvec(games[i][2].proposal)[:5],
                rankvec(games[i][3].proposal)[:5],
            )
            for i in remain[:4]
        ]
        msg = (
            "Write only def change(q,left): invent an intervention to expose different outcomes in unresolved ties. Experiments already tried adding one, doubling, halving based on parity. Remaining (steps left,first five coordinates of q in two branches) "
            + str(examples)
            + " Earlier results "
            + str([v for k, v in log.items() if k.startswith("attack")])
            + ". Transform a flat integer list q in [-1000,1000] and return a new integer list of equal length. left is 1,2,3. Same code applied to both. Use a list comprehension, comparisons, if, abs, len, range. No import, floats or division. Under four lines."
        )
        k = "attack" + str(g)
        txt = request(
            LIVE if live else None, book, k, msg, 350089 + g, 140, 0.4 + 0.2 * g
        )
        try:
            ids = set(split(decode(txt, "change")))
            log[k] = dict(breaks=len(ids), new=len(ids - seen))
            seen.update(ids)
        except Exception as e:
            log[k] = type(e).__name__ + " " + str(e)[:60]
        print(k, log[k], flush=True)
    put(ROOT / "revisions.json", book)
    put(ROOT / "feedback.json", log)


if __name__ == "__main__":
    adapt(Path(sys.argv[1]), len(sys.argv) > 2)
