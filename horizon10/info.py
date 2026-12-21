"""Unknown group variant. One decision tree must serve the union of conflicting worlds."""

from .four import *
from functools import lru_cache


def program(S, goals, readers, scores):
    # Test every threshold available to the fixed two-neighborhood instrument.
    @lru_cache(None)
    def dp(env):
        for k in sorted(S):
            if all(scores[k][v] >= goals[v] for v in env):
                return 0, k
        candidates = []
        for p in sorted(readers):
            for u in sorted({scores[p][j] for j in env})[:-1]:
                x = tuple(j for j in env if scores[p][j] <= u)
                y = tuple(j for j in env if scores[p][j] > u)
                l, a = dp(x)
                r, b = dp(y)
                if max(l, r) < 99:
                    candidates.append((1 + max(l, r), [p, u, a, b]))
        return min(candidates, key=lambda c: c[0], default=(99, None))

    return dp


def extra(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    W = json.loads((ROOT / ("joint" + str(name) + ".json")).read_bytes())["worlds"]
    U = totals(V, b)
    F = []
    for k in W:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    edge = graph(len(V), fibers(V, 3))
    sensors = graph(len(V), fibers(V, 2))
    groups = {}
    for r in json.loads((ROOT / ("four" + str(name) + ".json")).read_bytes())[
        "records"
    ]:
        groups.setdefault(r["start"], []).append([W.index(w) for w in r["worlds"]])
    log = {}
    counts = Counter()
    for start, sets in groups.items():
        env = tuple(sorted({k for q in sets for k in q}))
        T = edge[start] | {start}
        reads = sensors[start] | {start}
        goal = tuple(map(max, zip(*(F[t] for t in T))))
        common = [
            (t, u)
            for t in sorted(reads)
            for u in sorted({F[t][v] for v in env})
            if all(min(F[t][v] for v in g) <= u < max(F[t][v] for v in g) for g in sets)
        ]
        d, tree = program(T, goal, reads, F)(env)
        if tree is not None:
            for k in env:
                a = tree
                while type(a) == list:
                    p, u, x, y = a
                    assert p in reads
                    a = x if F[p][k] <= u else y
                assert a in T and F[a][k] == goal[k]
        more = [t for t, f in enumerate(F) if all(f[j] >= goal[j] for j in env)]
        counts.update(
            starts=1,
            multiple=int(len(sets) > 1),
            common_threshold=int(bool(common)),
            expanded=int(bool(more)),
        )
        counts[str(d)] += 1
        log[start] = dict(
            groups=len(sets),
            worlds=[W[i] for i in env],
            common=common[:1],
            depth=d,
            tree=tree,
            expanded=more[:1],
        )
    print(name, counts, flush=True)
    return dict(stats=counts, starts=log)


if __name__ == "__main__":
    a, b, _ = seed(Path(sys.argv[1]))
    Z = bundles(a)
    for name in (334, 336, 341):
        put(ROOT / ("info" + str(name) + ".json"), extra(name, Z, b))
