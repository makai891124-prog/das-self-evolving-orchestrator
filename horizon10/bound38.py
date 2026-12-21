"""Refute EVERY shared extra endpoint under a five-question, one-wrong-answer budget."""

from .robust import *


def examine(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    prior = json.loads((ROOT / ("radius" + str(name) + ".json")).read_bytes())
    W = prior["worlds"]
    U = totals(V, b)
    F = []
    for k in W:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    candidates = (1 << len(V)) - 1
    data = {}
    for k in prior["starts"]:
        i = int(k)
        one = links[i] | {i}
        two = one.union(*(links[t] for t in one))
        goal = tuple(map(max, zip(*(F[t] for t in one))))
        q = reads[i] | {i}
        levels = surfaces(F, goal, one, two, q)
        # A fixed first reply cannot eliminate ANY world under one corruption.
        # Truthful remaining replies must therefore handle all worlds at depth four.
        candidates &= levels[4]
        data[i] = (goal, one, two, q, levels)
    assert candidates.bit_count() == 9
    refutations = {}
    cache = {}
    for bit in atoms(candidates):
        t = bit.bit_length() - 1

        def priority(i):
            return -next(j for j, m in enumerate(data[i][4]) if bit & m)

        for i in sorted(data, key=priority):
            goal, one, two, q, levels = data[i]
            if bit & levels[0]:
                continue
            new = t if t in two and t not in one else None
            key = i, new
            if key not in cache:
                cache[key] = tree(
                    F, goal, q, one | ({t} if t in two else set()), True, 5
                )
            if cache[key] is None:
                refutations[t] = dict(
                    start=i, available=t in two, clean_depth=-priority(i)
                )
                break
        print(name, t, refutations.get(t, "feasible"), flush=True)
    return dict(size=len(V), clean4=candidates.bit_count(), impossible5=refutations)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for k in (334, 336, 341):
        put(ROOT / ("bound" + str(k) + ".json"), examine(k, Z, b))
