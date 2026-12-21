"""Second-stage local model. Select a cache boundary for a deterministic computation."""

from .behavior.blind import *


def features(fn):
    slots = ["side", "raw", "effect", "position", "symbol"]
    if len(fn.body) != 1 or [x.arg for x in fn.args.args] != slots:
        raise ValueError("signature")
    node = fn.body[0]
    if not isinstance(node, ast.Return) or not isinstance(
        node.value, (ast.List, ast.Tuple)
    ):
        raise ValueError("return list of input names")
    names = [ast.unparse(a) for a in node.value.elts]
    if any(s not in slots for s in names):
        raise ValueError("names required")
    return names


def samples(cache):
    study = read(ROOT / "choice.json")
    for tag in TAGS:
        chosen = study["by_domain"][tag]["selected"]
        for i, (loc, w) in enumerate(oldcases(tag, cache, 0, False, chosen)):
            if i == 12:
                break
            group = []
            for side, s in enumerate(w["qs"]):
                for j, q in enumerate(s.values()):
                    k = (
                        tuple(w["proj"][i] for i in rankvec(q))
                        if w["proj"]
                        else tuple(q)
                    )
                    group.append(
                        (
                            dict(
                                side=side,
                                raw=tuple(q),
                                effect=k,
                                position=w["pos"],
                                symbol=j,
                            ),
                            w["seq"][side][j],
                        )
                    )
            yield group


def fit(names, data):
    extra = wrong = 0
    for group in data:
        seen = {}
        for row, answer in group:
            label = tuple(row[k] for k in names)
            if label in seen:
                extra += 1
                wrong += int(seen[label] != answer)
            else:
                seen[label] = answer
    # Uniform sufficient condition for this pinned deterministic dataflow.
    valid = "side" in names and ("effect" in names or "raw" in names)
    return dict(columns=names, hits=extra, bad=wrong, certified=valid)


def advise(cache, live=False):
    book = {} if live else read(SRC / "boundaries35.json")
    data = list(samples(cache))
    log = {}
    for g in range(4):
        k = "reuse" + str(g)
        msg = (
            "Write Python def reuse(side,raw,effect,position,symbol): return a list of the argument names to memoize the final report, one return statement only. Our local verifier saved objective calls from 21183 to 15700 yet did not speed up. It still executes many expensive state transitions. A fresh table is created inside one pair of histories. side identifies the starting history. position is fixed inside a pair. symbol names an intervention. raw is its first query. effect is a certified identifier of the complete first response including coordinates seen by the writer. The intervention is used only once to create raw. After the response each side executes the same deterministic writer until termination. Find a minimal safe key maximizing reuse across interventions. Previous feedback: "
            + str(log)
        )
        reply = request(
            LIVE if live else None, book, k, msg, 351011 + g, 85, 0.2 + 0.2 * g
        )
        try:
            log[k] = fit(features(decode(reply, "reuse")), data)
        except Exception as e:
            log[k] = dict(error=type(e).__name__ + " " + str(e)[:60])
        print(k, log[k], flush=True)
    eligible = [k for k, v in log.items() if v.get("certified") and not v["bad"]]
    best = max(
        eligible, key=lambda k: (log[k]["hits"], -len(log[k]["columns"])), default=None
    )
    put(SRC / "boundaries35.json", book)
    put(SRC / "reuse35.json", dict(log=log, best=best))


SRC = ROOT.parent
if __name__ == "__main__":
    advise(Path(sys.argv[1]), len(sys.argv) > 2)
