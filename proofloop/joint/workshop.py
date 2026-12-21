"""Run proposals under a bounded interpreter, then give the writers the observed reversals."""

from .budget import *


def draft(live=False):
    book = {} if live else read(ROOT / "programs.json")
    notes = read(ROOT / "advice.json")
    dev = list(development())
    log = {}
    for i in range(6):
        for j, role in enumerate(["move", "disprove", "observe"]):
            k = role + str(i)
            prior = [
                (book[x]["text"][:190], v) for x, v in log.items() if x.startswith(role)
            ][-2:]
            spec = [
                "Invent def move(b,u,v,r,t): a query that is itself a solution and helps construct future ones. Inputs b best, u another elite, v last query, r random vector all equal length integer lists in [-1000,1000], t sequential index from zero. Return one integer list of same length. At most 24 queries after two restarts, updates on every query. Some tasks return thresholded inputs, some continuous. Repeating a point wastes a proposal. Net is wins minus losses vs three restarts, feedback vs frozen archive, random vs same count of random probes. Improve these.",
                "Invent a negative control def disprove(Y): receiving a list Y of integer loss ranks in query order (smaller is better), output a new list of integer scores of same length that disrupts useful information without removing trials. It will be used to replay search and detect spurious credit.",
                "Invent def observe(Y): extract 1 to 5 integer statistics in [-100,100] from the 36 or fewer integer loss ranks in query order. A router will use them to choose more restarts versus generated adaptive search. Return a short integer list.",
            ][j]
            msg = (
                facts()
                + " "
                + notes["critic" + str([1, 2, 0][j])]["answer"][:180]
                + " "
                + spec
                + " Earlier programs and actual paired results: "
                + str(prior)
                + ". Try a different mechanism if stalled. Use only Python integer lists, list comprehensions, range, len, sum, abs, min, max, comparisons, + - * // %. No imports, floats, division with /, .index, sorting keys or random calls. Under five lines."
            )
            txt = request(
                RECEIPTS if live else None,
                book,
                k,
                msg,
                391803 + i * 5 + j,
                154,
                0.18 + 0.105 * i,
            )
            try:
                fn = decode(txt, role)
                if role == "move":
                    v = probe(fn, dev)
                elif role == "disprove":
                    v = counter(fn, dev)
                else:
                    values = [feature(fn, b[1]) for r, b, s in dev]
                    v = dict(distinct=len(set(values)), tasks=len(values))
            except Exception as ex:
                v = dict(error=type(ex).__name__ + " " + str(ex)[:55])
            log[k] = v
            print(k, v, flush=True)
    put(ROOT / "programs.json", book)
    put(ROOT / "cycles.json", log)


def feature(fn, block):
    y = interpret(fn, order([y for y, x in block]))
    if (
        type(y) != list
        or not 1 <= len(y) <= 5
        or any(type(v) != int or abs(v) > 100 for v in y)
    ):
        raise ValueError("observation")
    return tuple(y)


if __name__ == "__main__":
    draft(len(sys.argv) > 1)
