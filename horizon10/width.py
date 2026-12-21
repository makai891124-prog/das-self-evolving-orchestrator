"""Swap equal total exchange widths. Check fixed targets against raw endpoint masks."""

from .when import *
from .codes import seed, bundles, states, fibers, graph, totals, pairs
from itertools import combinations
from functools import reduce
from operator import or_


def encode(items):
    return sum(1 << j for j in items)


def run(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    result = {}
    for name, worlds in json.loads((ROOT / "alphabet.json").read_bytes()).items():
        V, _ = states(Z[int(name)], b)
        U = totals(V, b)
        F = []
        for i in worlds["worlds"]:
            top = 200 + pairs(Z[i], b)
            F.append([top - v - u for v, u in zip(totals(V, Z[i]), U)])
        F = list(zip(*F))
        star = {
            k: [sorted(e | {i}) for i, e in enumerate(graph(len(V), fibers(V, k)))]
            for k in [2, 3]
        }
        ends = {k: [encode(S) for S in g] for k, g in star.items()}
        best = [tuple(front(F[t] for t in e)) for e in star[3]]
        menu = [tuple(join(S, F[i])) for i, S in enumerate(best)]
        limits = [
            {v: encode(i for i, y in enumerate(col) if y >= v) for v in set(col)}
            for col in zip(*F)
        ]

        def gates(v, group):
            return reduce(int.__and__, [limits[k][v[k]] for k in group])

        def options(i, w, goal):
            first, last = w
            reach = reduce(or_, (ends[last][j] for j in star[first][i]))
            needs = [gates(goal, [k]) for k in range(4)]
            if not all(reach & x for x in needs):
                return "unreachable", None
            if reach & reduce(int.__and__, needs):
                return "static", 1
            early = all(reach & gates(goal, group) for group in laws(F[i]))
            width = 5
            for j in star[first][i]:
                z = ends[last][j]
                if not all(z & x for x in needs):
                    continue
                sets = [z & gates(goal, h) for h in laws(F[j])]
                if not all(sets):
                    continue
                # Minimum number of distinct contingent endpoints. An endpoint
                # serves several blocks iff their masks have nonempty intersection.
                masks = [
                    sum(1 << k for k in take)
                    for h in range(1, len(sets) + 1)
                    for take in combinations(range(len(sets)), h)
                    if reduce(int.__and__, (sets[k] for k in take))
                ]
                possible = {0}
                for count in range(1, len(sets) + 1):
                    possible = {x | y for x in possible for y in masks}
                    if (1 << len(sets)) - 1 in possible:
                        width = min(width, count)
                        break
                if width == 2:
                    break
            late = width <= 4
            return (
                "either"
                if early and late
                else "early" if early else "late" if late else "incompatible"
            ), (width if late else None)

        counts = defaultdict(Counter)
        flips = Counter()
        witness = {}
        for i, g in enumerate(star[3]):
            reachable = {
                s: reduce(or_, (ends[int(s[1])][j] for j in star[int(s[0])][i]))
                for s in ("23", "32")
            }
            same = reachable["23"] == reachable["32"]
            counts["endpoints"]["same" if same else "different"] += 1
            static = list(front(v for j in g for v in best[j]))
            if tuple(map(max, zip(*static))) in static:
                continue
            early = join(static, F[i])
            late = list(front(v for j in g for v in menu[j]))
            for goal in front(early + late):
                if covers(static, goal):
                    continue
                flags = {}
                for w in ["22", "23", "32", "33"]:
                    code, n = options(i, list(map(int, w)), goal)
                    flags[w] = code
                    counts[w][code] += 1
                    if n:
                        counts["branches" + w][n] += 1
                if flags["33"] not in ("early", "either", "late"):
                    raise ValueError("goal")
                if ("early" if goal in early else "") and flags["33"] == "late":
                    raise ValueError("early")
                if goal in late and flags["33"] == "early":
                    raise ValueError("late")
                pair = (flags["23"], flags["32"])
                flips[str(pair)] += 1
                if pair[0] != pair[1]:
                    early_ok = lambda x: x in ("early", "either")
                    late_ok = lambda x: x in ("late", "either")
                    if early_ok(pair[0]) == early_ok(pair[1]) and late_ok(
                        pair[0]
                    ) != late_ok(pair[1]):
                        counts["separation"]["early_agrees_late_changes"] += 1
                    if same:
                        counts["separation"]["same_endpoints"] += 1
                    witness.setdefault(
                        str(pair),
                        dict(start=i, goal=goal, initial=F[i], equal_terminals=same),
                    )
        if sum(flips.values()) != 1799:
            raise ValueError("wrong v30 comparison")
        result[name] = dict(counts=counts, swap=flips, witness=witness)
        print(name, dict(counts), flips, flush=True)
    put(ROOT / "width.json", result)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
