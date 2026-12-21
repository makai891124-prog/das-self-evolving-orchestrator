"""Minimal incompatible groups of worlds in an extended Latin panel."""

from .bridges import *
from .alignment import partition
from itertools import combinations
from functools import lru_cache


def atoms(mask):
    while mask:
        a = mask & -mask
        yield a
        mask -= a


def minimal(values):
    antichain = []
    for x in sorted(set(values), key=lambda z: (z.bit_count(), z)):
        if not any(m & x == m for m in antichain):
            antichain.append(x)
    return tuple(antichain)


@lru_cache(10000)
def obstructions(full, missing):
    # A bad set must meet the complement of every terminal's support.
    work = (0,)
    for edge in missing:
        if not edge:
            return ()
        work = minimal(
            y for v in work for y in ([v] if edge & v else [v | b for b in atoms(edge)])
        )
    return work


def badsets(width, support):
    full = (1 << width) - 1
    return obstructions(full, minimal(full ^ x for x in support))


def dual_check(width):
    # Bit j indexes the subset whose membership vector is j.
    full = (1 << width) - 1
    universe = (1 << (1 << width)) - 1
    columns = {}
    for bit in atoms(full):
        run = (1 << bit) - 1
        columns[bit] = (universe // ((1 << (2 * bit)) - 1)) * (run << bit)

    @lru_cache(1024)
    def cone(mask, up):
        result = universe
        for bit in atoms(mask if up else full ^ mask):
            result &= columns[bit] if up else ~columns[bit]
        return result

    def verify(facets, bad):
        good = excluded = 0
        for x in facets:
            good |= cone(x, False)
        for x in bad:
            excluded |= cone(x, True)
            if not all(good & (1 << (x ^ bit)) for bit in atoms(x)):
                raise ValueError("nonminimal")
        if good & excluded or good | excluded != universe:
            raise ValueError("incomplete dual")

    return verify


def analyze(name, a, b, Z):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    if len(D) != 6:
        raise ValueError("six fixed lines")
    V, _ = states(root, b)
    W = sorted(
        [k for k, z in enumerate(Z) if loss(z, D) <= 1],
        key=lambda k: (loss(Z[k], D), k),
    )
    if len(W) != 18:
        raise ValueError("worlds")
    F = []
    U = totals(V, b)
    for k in W:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    edge = [q | {j} for j, q in enumerate(graph(len(V), fibers(V, 3)))]
    sensors = [q | {j} for j, q in enumerate(graph(len(V), fibers(V, 2)))]
    partitions = [partition(q) for q in F]
    verify = dual_check(len(W))
    witnesses = {}
    counts = Counter()
    totals_by_size = Counter()
    maxima = Counter()
    examples = {}
    for i, T in enumerate(edge):
        target = tuple(map(max, zip(*(F[t] for t in T))))
        hit = {
            t: sum(1 << k for k, (u, v) in enumerate(zip(F[t], target)) if u == v)
            for t in sorted(T)
        }
        facets = set(hit.values())
        bad = badsets(len(W), facets)
        verify(facets, bad)
        sizes = Counter(x.bit_count() for x in bad)
        maxima[max(sizes, default=0)] += 1
        if any(x.bit_count() > 2 and x < 16 for x in bad):
            counts["old_pair_gap"] += 1
        totals_by_size.update(sizes)
        for size in sizes:
            counts["order" + str(size)] += 1
        for x in bad:
            m = x.bit_count()
            if m not in examples:
                if any(mask & x == x for mask in facets):
                    raise ValueError("false obstruction")
                # Independent check directly against raw terminal scores.
                ids = [j for j in range(len(W)) if (1 << j) & x]
                if any(all(F[t][w] == target[w] for w in ids) for t in T):
                    raise ValueError("intersection")
                leave = {
                    W[j]: min(
                        t for t in T if all(F[t][w] == target[w] for w in ids if w != j)
                    )
                    for j in ids
                }
                examples[m] = dict(
                    start=i,
                    worlds=[W[j] for j in ids],
                    goals=[target[j] for j in ids],
                    drop_one=leave,
                    terminals=len(T),
                )
        # Here a read at j only reveals a signal. Keep the same terminal set T.
        flags = set()
        for j in sorted(sensors[i]):
            blocks = partitions[j]
            obstruction = [
                min((x.bit_count() for x in bad if (x & g) == x), default=0)
                for g in blocks
            ]
            if not any(obstruction):
                flags.add("possible")
            if any(k > 2 for k in obstruction):
                flags.add("one_block_misleads")
            if any(obstruction) and 2 not in obstruction:
                flags.add("whole_sensor_misleads")
                if i not in witnesses:
                    blocks_actual = laws(F[j])
                    fails = []
                    for group in blocks_actual:

                        def can(g):
                            return any(all(F[t][w] == target[w] for w in g) for t in T)

                        if not all(can(p) for p in combinations(group, 2)):
                            raise ValueError("pair failed")
                        if not can(group):
                            fails.append([W[w] for w in group])
                    if not fails:
                        raise ValueError("false signal")
                    witnesses[i] = dict(pivot=j, signal=F[j], bad_blocks=fails)
            if any(obstruction) and not any(k in (2, 3) for k in obstruction):
                flags.add("triple_sensor_misleads")
        counts.update(sorted(flags))
    if counts["old_pair_gap"] != 62:
        raise ValueError("v33 replication")
    return dict(
        worlds=W,
        starts=len(V),
        counts=counts,
        obstruction_counts=totals_by_size,
        max_order=maxima,
        examples=examples,
        actual_signals=witnesses,
    )


def run(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    result = {}
    for name in [334, 336, 341]:
        d = analyze(name, a, b, Z)
        print(name, d["counts"], d["max_order"], flush=True)
        put(ROOT / ("joint" + str(name) + ".json"), d)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
