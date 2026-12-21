"""Test whether two orthogonal edges can meet the three prescribed borders.

The digit representation and square numbering are those of extension.py.
No remote statement or agent files are needed for this combinatorial test.
"""

from combinatorics.rectangles import pairs, check
from combinatorics.extension import json, Path, sys, put

HERE = Path(__file__).resolve().parent
from itertools import combinations, permutations, product
from collections import Counter

ID = tuple(range(10))
BORDERS = (ID, (0, 2, 1, 4, 3, 6, 7, 8, 9, 5), (0, 3, 4, 1, 2, 7, 5, 9, 6, 8))


def inverse(p):
    return tuple(p.index(i) for i in ID)


def relative(a, b):
    return tuple(a.index(i) for i in b)


def cycle(p, i):
    v = [i]
    while p[v[-1]] != i:
        v.append(p[v[-1]])
    return v


def parts(p):
    blocks = []
    marked = 0
    for i in ID:
        if (marked >> i) & 1:
            continue
        c = cycle(p, i)
        if len(c) not in (1, 2, 5):
            return None
        blocks.append(c)
        for j in c:
            marked |= 1 << j
    if sorted(map(len, blocks)) != [1, 2, 2, 5]:
        return None
    return sorted(blocks, key=len)


def joint(left, right, u, v):
    # Enumerate all bijections h with left h = h u, then test right h = h v.
    P = parts(left)
    Q = parts(u)
    if not P or not Q:
        return
    for swap, i, j, k in product(range(2), range(2), range(2), range(5)):
        h = [-1] * 10
        for m, n, off in [(0, 0, 0), (1, 1 + swap, i), (2, 2 - swap, j), (3, 3, k)]:
            for t, x in enumerate(Q[m]):
                h[x] = P[n][(t + off) % len(P[n])]
        if all(right[h[x]] == h[v[x]] for x in ID):
            yield tuple(h)


def line(q, r, c):
    # Match each symbol in the pivot column to its position in the pivot row.
    inv = inverse(q[r * 10 : r * 10 + 10])
    return tuple(inv[q[j]] for j in range(c, 100, 10))


def fit_order(squares, rc, role, flip, h):
    r, c = rc
    f = line(squares[0], r, c)
    if flip:
        f = inverse(f)
    # New column indexed by target value at the designated center.
    g = tuple(f[h[x]] for x in inverse(BORDERS[role[0]]))
    out = [None] * 3
    for t, q in zip(role, squares):
        z = tuple(q[j * 10 + i] if flip else q[i * 10 + j] for i in h for j in g)
        sign = inverse(z[:10])
        out[t] = tuple(sign[x] for x in z)
    if (
        check(out) != 10
        or tuple(q[::10] for q in out) != BORDERS
        or any(q[:10] != ID for q in out)
    ):
        raise ArithmeticError("border")
    return out


def scan(sq, nb):
    count = Counter()
    found = {}
    targets = [
        (order, relative(a, b), relative(a, c))
        for order in permutations(range(3))
        for a, b, c in [tuple(BORDERS[j] for j in order)]
    ]
    if not all(parts(u) and parts(v) for _, u, v in targets):
        raise ValueError("incorrect cycle type")
    for i, neighbors in enumerate(nb):
        if len(neighbors) < 2:
            continue
        if any(pairs(sq[i], sq[j]) != 100 for j in neighbors):
            raise ValueError("center")
        for r, c in product(ID, repeat=2):
            f = line(sq[i], r, c)
            groups = {}
            for j in sorted(neighbors):
                other = line(sq[j], r, c)
                a = relative(f, other)
                blocks = parts(a)
                if blocks:
                    groups[j] = (other, a, sorted(blocks[3]))
            count["pivots"] += len(neighbors) * (len(neighbors) - 1) // 2
            for j, k in combinations(groups, 2):
                count["both"] += 1
                y, left, yl = groups[j]
                z, right, zl = groups[k]
                if yl != zl:
                    continue
                count["sameFive"] += 1
                for flip in (False, True):
                    if flip:
                        left, right = relative(inverse(f), inverse(y)), relative(
                            inverse(f), inverse(z)
                        )
                    for role, u, v in targets:
                        h = next(joint(left, right, u, v), None)
                        if h is None:
                            continue
                        triple = fit_order([sq[i], sq[j], sq[k]], (r, c), role, flip, h)
                        score = pairs(sq[j], sq[k])
                        if sorted(pairs(a, b) for a, b in combinations(triple, 2)) != [
                            score,
                            100,
                            100,
                        ]:
                            raise ValueError("score")
                        count["matches"] += 1
                        if flip:
                            count["transposed"] += 1
                        found.setdefault(
                            (i, j, k),
                            dict(
                                center=i,
                                others=[j, k],
                                pivot=[r, c],
                                transposed=flip,
                                role=role,
                                quality=score,
                                digits=["".join(map(str, q)) for q in triple],
                            ),
                        )
    return dict(count=count, wedges=list(found.values()))


def audit(g, ext):
    sq = list(map(lambda q: tuple(map(int, q)), ext["digits"]))
    if sq[: len(g["squares"])] != list(map(tuple, g["squares"])):
        raise ValueError("prefix")
    nb = [set() for _ in sq]
    for i, z in enumerate(g["profile"] + ext["new"]):
        for j in z["adjacent"]:
            nb[i].add(j)
            nb[j].add(i)
    result = scan(sq, nb)
    print(
        result["count"],
        len(result["wedges"]),
        Counter(x["quality"] for x in result["wedges"]),
        flush=True,
    )
    return result


if __name__ == "__main__":
    put(
        HERE / "corners.json",
        audit(
            *(json.loads(Path(p).read_text(encoding="utf-8-sig")) for p in sys.argv[1:])
        ),
    )
