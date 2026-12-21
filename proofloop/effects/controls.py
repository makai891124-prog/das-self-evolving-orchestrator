"""Recover which parts of the executor can invalidate a claim of paid change.
Run an independent search with no proposal text and no inherited challenge agenda.
"""

from .evolve import *


def interventions(P, bank, off):
    # Intervene on every mutable snapshot field. Freeze administrative inputs.
    # Only donor values already represented in the development pool are available.
    seen = [sorted(set(v[j] for pair in P for v in pair)) for j in range(len(P[0][0]))]
    changed = defaultdict(set)
    counts = Counter()
    evidence = defaultdict(dict)
    fields_ = None
    for n, (v, _) in enumerate(P):
        seq = bank[False, 23, off][n % 6]
        real = list(run_one(v, seq))
        if fields_ is None:
            fields_ = [p for p, _ in flatten(real[0])]
        rows = [tuple(val for _, val in flatten(z)) for z in real]
        for j, domain in enumerate(seen):
            w = change(v, [(j, domain[(domain.index(v[j]) + 1) % len(domain)])])
            if w == v:
                continue
            counts[j] += 1
            unresolved = set(range(len(fields_))) - changed[j]
            for i, r in enumerate(run_one(w, seq)):
                values = tuple(z for _, z in flatten(r))
                for k in list(unresolved):
                    if rows[i][k] != values[k]:
                        changed[j].add(k)
                        unresolved.remove(k)
                        evidence[j][k] = [n, i]
    # Anchor to actual service observations, without prescribing which estimates proxy them.
    targets = [i for i, path in enumerate(fields_) if path[0] == 3]
    null = [j for j in counts if changed[j].isdisjoint(targets)]
    contaminated = sorted(set(k for j in null for k in changed[j]))
    return dict(
        counts=counts,
        support={j: sorted(s) for j, s in changed.items()},
        silent=null,
        reject=contaminated,
        first=evidence,
    )


def control(cache, off):
    trials = []
    items = []
    labels = []
    stages = []
    docs = []
    pending = []
    rejected = set()
    for i, (g, t) in enumerate(zip(panels(), TESTS)):
        bank = routes(restore(t, cache))
        block = bank[False, 23, off]
        doc = [[list(vars(z).values()) for z in menu] for _, menu in block[0]]
        if off and any(x[3] for menu in doc for x in menu):
            raise ValueError("tool retained")
        docs.append(doc)
        y = loss(outcomes(g, bank, False, 23, off))
        items.extend(g)
        labels.extend(y)
        diagnosis = interventions(g, bank, off)
        rejected.update(diagnosis["reject"])
        trials.extend(
            [
                ("prefix", i, list(range(8))),
                ("random", i, Random(255320 + i).sample(range(48), 8)),
            ]
            + pending
        )
        pool = fit_pool(trials, items, labels, docs, [("trace", list(range(256)))])
        choice = {
            name: min((p for p in pool if test(p)), key=quality)
            for name, test in [
                ("prefix", lambda p: p["origin"] == "prefix"),
                ("random", lambda p: p["origin"] == "random"),
                ("bare", lambda p: True),
                ("audited", lambda p: p["channel"] not in rejected),
            ]
        }
        best = choice["bare"]
        z = rank_observer(best, perceive(g, best, docs[best["index"]]))
        proof, words = rare(g, bank, z, y, off)
        pending = [("rebuttal", i, w) for w in words]
        stages.append(dict(diagnostic=diagnosis, choice=choice, challenge=proof))
        print(
            t,
            off,
            diagnosis["silent"],
            diagnosis["reject"],
            best["origin"],
            best["channel"],
            best["training"],
            flush=True,
        )
    return dict(logs=stages, training=labels, docs=docs, final=choice)


if __name__ == "__main__":
    for off in [False, True]:
        put(
            HOME / ("isolated.json" if off else "bare.json"),
            control(Path(sys.argv[1]), off),
        )
