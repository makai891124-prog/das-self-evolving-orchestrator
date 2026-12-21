"""Find a minimum feedback alphabet for one declared terminal guarantee.
The starting score is hidden. Only the score after move one can be reported.
"""

from .bridges import *
from functools import lru_cache


def alphabets(S, G):
    # Cache local transition signatures, independent of the start.
    first = [list(front(S[k] for k in e | {j})) for j, e in enumerate(G)]
    observe = []
    oracle = []
    for j, P in enumerate(first):
        menu = dict.fromkeys(P)
        observe.append(set(front(p for p, _ in joins(menu, S[j]))))
        oracle.append(tuple(max(col) for col in zip(*P)))

    @lru_cache(None)
    def needed(j, v):
        # A continuation can serve multiple observed values if it meets
        # the thresholds in every world sharing each of those values.
        blocks = laws(S[j])
        masks = {}
        for k in sorted(G[j] | {j}):
            mask = sum(
                1 << t
                for t, group in enumerate(blocks)
                if all(S[k][i] >= v[i] for i in group)
            )
            if mask:
                masks.setdefault(mask, k)
        full = (1 << len(blocks)) - 1
        paths = {0: ()}
        for a, k in masks.items():
            for u, t in list(paths.items()):
                if (a | u) not in paths or len(t) + 1 < len(paths[a | u]):
                    paths[a | u] = t + (k,)
        best = paths.get(full)
        if not best:
            raise ValueError("not covered")
        # Separate check: enumerate covers by increasing number of leaves.
        for d in range(1, len(best)):
            if any(
                all(any(m >> i & 1 for m in chosen) for i in range(len(blocks)))
                for chosen in combinations(masks, d)
            ):
                raise ValueError("smaller cover")
        return best

    counts = Counter()
    witness = {}
    for i, N in enumerate(G):
        star = N | {i}
        L = set(front(p for j in star for p in first[j]))
        index = defaultdict(list)
        for j in sorted(star):
            for p in observe[j]:
                index[p].append(j)
        B = set(front(index))
        T = set(front(oracle[j] for j in star))
        if not all(covers(B, p) for p in L) or not all(covers(T, p) for p in B):
            raise ValueError("nested")
        counts["starts"] += 1
        counts["feedback_helpful"] += int(B != L)
        counts["identity_helpful"] += int(T != B)
        counts["both_gaps"] += int(B != L and T != B)
        maxsize = 1
        for p in sorted(B):
            if p in L:
                continue
            # Every pivot capable of reaching this undominated vector must
            # have it on its local frontier as well.
            n, j, leaves = min((len(needed(j, p)), j, needed(j, p)) for j in index[p])
            if n == 1:
                raise ValueError("static solution")
            counts["symbols_" + str(n)] += 1
            maxsize = max(maxsize, n)
            if n not in witness:
                dispatch = {}
                for group in laws(S[j]):
                    u = next(k for k in leaves if all(S[k][b] >= p[b] for b in group))
                    dispatch[S[j][group[0]]] = u
                if tuple(S[dispatch[o]][a] for a, o in enumerate(S[j])) != p:
                    raise ValueError("replay")
                witness[n] = dict(
                    i=i, pivot=j, signal=S[j], goal=p, dispatch=dispatch, old=sorted(L)
                )
        counts["max_needed_" + str(maxsize)] += 1
    return dict(totals=counts, witnesses=witness)


def compress(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    result = {}
    for s, t in json.loads((ROOT / "bridges.json").read_bytes()).items():
        x = Z[int(s)]
        D = max(packing(m for _, m in near(x, b, ALL, 0, 0, 0)), key=len)
        V, _ = states(x, b)
        domains = [i for i, z in enumerate(Z) if cost0(z, D)]
        if len(domains) != t["pairs"] or not t["A"]["closed"] or t["B"]["n"] != 1:
            raise ValueError("other closures")
        F = []
        for i in domains:
            top = 200 + pairs(Z[i], b)
            S = [top - u for u in totals(V, Z[i])]
            F.append([q - r for q, r in zip(S, totals(V, b))])
        if len({q.index(max(q)) for q in F}) != 1:
            raise ValueError("maxima")
        states4 = list(zip(*F))
        row = alphabets(states4, graph(len(V), fibers(V, 3)))
        row.update(
            worlds=domains,
            peaks=list(map(max, F)),
            sensor_sizes=Counter(len(set(v)) for v in states4),
        )
        result[s] = row
        print(s, row["totals"], flush=True)
    put(ROOT / "alphabet.json", result)


if __name__ == "__main__":
    compress(Path(sys.argv[1]))
