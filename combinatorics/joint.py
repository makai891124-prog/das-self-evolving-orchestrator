"""Maximize three pairwise projection counts over independent candidate pools.

The result is exact within the supplied finite pools. This does not bound
unlisted alternatives. Candidates are flattened, border-preserving Latin squares.
"""

from .symbol_cover import check


def best_triple(base, pools):
    n = check(base)
    if len(pools) != 3:
        raise ValueError("need three pools")
    groups = []
    for old, alternatives in zip(base, pools):
        unique = {tuple(old): None}
        for v in alternatives:
            q = tuple(v)
            if (
                len(q) != len(old)
                or q[:n] != tuple(old[:n])
                or q[::n] != tuple(old[::n])
            ):
                raise ValueError("border changed")
            check((q, q, q))
            unique[q] = None
        groups.append(list(unique))

    def count(x, y):
        return len(set(zip(x, y)))

    a, b, c = groups
    ac = [bytes(count(x, z) for z in c) for x in a]
    bc = [bytes(count(y, z) for z in c) for y in b]
    peak = list(map(max, bc))
    best = -1
    multiplicity = 0
    visited = 0
    for i, x in enumerate(a):
        upper = max(ac[i])
        order = None
        for j, y in enumerate(b):
            xy = count(x, y)
            if xy + upper + peak[j] < best:
                continue
            if order is None:
                order = sorted(range(len(c)), key=ac[i].__getitem__, reverse=True)
            for k in order:
                if xy + ac[i][k] + peak[j] < best:
                    break
                visited += 1
                total = xy + ac[i][k] + bc[j][k]
                if total > best:
                    best = total
                    witness = (x, y, c[k])
                    multiplicity = 0
                multiplicity += int(total == best)
    return dict(
        best=best,
        choices=witness,
        count=multiplicity,
        checked=visited,
        sizes=list(map(len, groups)),
    )
