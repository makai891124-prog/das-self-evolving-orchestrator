"""Finite four-way conflicts. Test information, extra actions and mixed actions separately."""

from .joint import *
from fractions import Fraction as Q
from scipy.optimize import linprog


def mixture(gaps):
    # Try the four leave-one-out witnesses and prove optimality by a dual lower bound.
    single = []
    for i in range(4):
        single.append(min((g[i], t) for t, g in gaps.items() if sum(g) == g[i]))
    d = [a for a, _ in single]
    value = 1 / sum(Q(1, x) for x in d)
    weights = [value / x for x in d]
    actions = {t: w for (_, t), w in zip(single, weights)}
    fails = any(sum(a * b for a, b in zip(g, weights)) < value for g in gaps.values())
    if fails:
        # Optimizer proposes a witness. Only exact rational checks decide.
        rows = [[-v for v in g] + [1] for g in gaps.values()]
        res = linprog(
            [0, 0, 0, 0, -1],
            A_ub=rows,
            b_ub=[0] * len(rows),
            A_eq=[[1, 1, 1, 1, 0]],
            b_eq=[1],
            method="highs",
        )
        if not res.success:
            raise ValueError("LP")

        def exact(x):
            return Q(float(x)).limit_denominator(100000)

        weights = list(map(exact, res.x[:4]))
        value = exact(res.x[4])
        actions = {
            t: exact(-v) for t, v in zip(gaps, res.ineqlin.marginals) if exact(-v)
        }
    if (
        min(weights + list(actions.values())) < 0
        or sum(weights) != 1
        or sum(actions.values()) != 1
    ):
        raise ValueError("mass")
    lower = min(sum(w * x for w, x in zip(weights, g)) for g in gaps.values())
    upper = max(sum(v * gaps[t][j] for t, v in actions.items()) for j in range(4))
    if lower != upper or lower != value:
        raise ValueError("duality")
    return (
        value,
        fails,
        dict(
            cost=d,
            weights=list(map(str, weights)),
            actions={t: str(w) for t, w in actions.items()},
        ),
    )


def examine(name, Z, b):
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
    edge = [q | {j} for j, q in enumerate(graph(len(V), fibers(V, 3)))]
    sensors = [q | {j} for j, q in enumerate(graph(len(V), fibers(V, 2)))]
    stats = Counter()
    record = []
    catalogs = Counter()
    for i, T in enumerate(edge):
        goal = tuple(map(max, zip(*(F[t] for t in T))))
        supported = {
            sum(1 << k for k, (x, y) in enumerate(zip(F[t], goal)) if x == y) for t in T
        }
        bad = [m for m in badsets(len(W), supported) if m.bit_count() == 4]
        if not bad:
            continue
        stats["starts"] += 1
        common = set(sensors[i])
        for m in bad:
            ids = [a.bit_length() - 1 for a in atoms(m)]
            worlds = [W[k] for k in ids]
            gaps = {t: tuple(goal[k] - F[t][k] for k in ids) for t in sorted(T)}
            pure = min(max(g) for g in gaps.values())
            if pure <= 0:
                raise ValueError("no obstruction")
            mixed, fallback, cert = mixture(gaps)
            # Fix goal from the small menu, never reset it to a new optimum.
            more = [t for t, v in enumerate(F) if all(v[k] >= goal[k] for k in ids)]
            distinguish = {j for j in sensors[i] if len({F[j][k] for k in ids}) > 1}
            common.intersection_update(distinguish)
            witness = None
            if distinguish:
                j = min(distinguish)
                low = min(F[j][k] for k in ids)
                selected = []
                for bit in (False, True):
                    at = [idx for idx, k in enumerate(ids) if (F[j][k] > low) == bit]
                    selected.append(
                        min(t for t, g in gaps.items() if all(g[w] == 0 for w in at))
                    )
                witness = dict(read=j, threshold=low, terminals=selected)
            stats.update(
                groups=1,
                extra_action=int(bool(more)),
                one_bit=int(bool(distinguish)),
                every_read=int(distinguish == sensors[i]),
                improved_mixed=int(mixed < pure),
                other_dual=int(fallback),
            )
            catalogs[f"{pure} to {mixed}"] += 1
            record.append(
                dict(
                    start=i,
                    worlds=worlds,
                    goals=[goal[k] for k in ids],
                    terminals=len(T),
                    pure=pure,
                    mixed=str(mixed),
                    certificate=cert,
                    larger=more[:1],
                    readers=len(sensors[i]),
                    separating=len(distinguish),
                    bit=witness,
                )
            )
        stats["common_pivot"] += int(bool(common))
    if stats["starts"] != 57 or stats["groups"] != 107:
        raise ValueError("v34 replication")
    print(name, stats, catalogs, flush=True)
    return dict(counts=stats, costs=catalogs, records=record)


def run35(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    for name in (334, 336, 341):
        put(ROOT / ("four" + str(name) + ".json"), examine(name, Z, b))


if __name__ == "__main__":
    run35(Path(sys.argv[1]))
