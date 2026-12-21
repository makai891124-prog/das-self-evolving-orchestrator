"""Detect origin dependence, decompose executable contrasts and retest their directions."""

from .condition_scope import *


def shift(x, n):
    X, Y, u, s = x
    return X, [v - n for v in Y], u, s - n


def at(fn, x, i):
    return pair(fn, shift(x, sorted(x[1])[i]))


def oriented(plan, x, fn):
    p = at(fn, x, plan["anchor"])
    if not p:
        return ()
    d = plan["directions"].get(str(p), 0)
    if not d:
        return ()
    return p if d > 0 else p[::-1]


def anchor():
    rr = rows()
    programs = read(HERE / "research.json")
    outcomes = {}
    tried = set()
    for k, t in programs.items():
        fn = decode(t["text"], "experiment")
        if "error" in read(HERE / "designs.json")[k]["result"]:
            continue
        v = tuple(pair(fn, r["x"]) for r in rr)
        if v in tried:
            continue
        tried.add(v)
        # An origin change preserving every within-row comparison.
        offsets = [min(r["x"][1] + [r["x"][3]]) - 1 for r in rr]
        raised = [pair(fn, shift(r["x"], n)) for r, n in zip(rr, offsets)]
        offsets = [max(r["x"][1] + [r["x"][3]]) + 1 for r in rr]
        lowered = [pair(fn, shift(r["x"], n)) for r, n in zip(rr, offsets)]
        outcomes[k] = sum(a != b for a, b in zip(raised, lowered))
    candidates = []
    for k, invalid in outcomes.items():
        if invalid == 0:
            continue
        fn = decode(programs[k]["text"], "experiment")
        for i in range(14):
            p = [at(fn, r["x"], i) for r in rr]

            def estimate(train):
                d = Counter()
                for j in train:
                    if p[j]:
                        a, b = p[j]
                        q = rr[j]["loss"]
                        d[str(p[j])] += diff(q[a], q[b])
                return {a: (1 if v > 0 else -1 if v < 0 else 0) for a, v in d.items()}

            held = []
            for tag in sorted({r["domain"] for r in rr}):
                direction = estimate(j for j, r in enumerate(rr) if r["domain"] != tag)
                held.append(
                    sum(
                        direction.get(str(p[j]), 0)
                        * diff(r["loss"][p[j][0]], r["loss"][p[j][1]])
                        for j, r in enumerate(rr)
                        if r["domain"] == tag and p[j]
                    )
                )
            candidates.append(
                dict(source=k, anchor=i, directions=estimate(range(len(rr))), cv=held)
            )
    ranked = sorted(
        candidates, key=lambda q: (-sum(q["cv"]), -min(q["cv"]), q["anchor"])
    )
    chosen = ranked[0]
    fn = decode(programs[chosen["source"]]["text"], "experiment")
    desc = report(rr, [oriented(chosen, r["x"], fn) for r in rr])
    print(outcomes, chosen, desc)
    put(
        HERE / "anchor.json",
        dict(changes=outcomes, ranking=ranked, chosen=chosen, development=desc),
    )


if __name__ == "__main__":
    anchor()
