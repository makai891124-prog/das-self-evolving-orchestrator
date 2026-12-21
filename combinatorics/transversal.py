"""Unlabelled exact covers of the transversals of a Latin square.
A transversal picks each row, column and symbol once. A resolution
partitions the cells into transversals. Two compatible resolutions
give two mutually orthogonal mates of the original square.
"""

from itertools import combinations
from .symbol_cover import check


def transversals(q):
    n = check([q] * 3)

    def visit(r, cols, letters, cells):
        if r == n:
            yield cells
            return
        for c in range(n):
            i = r * n + c
            a, b = 1 << c, 1 << q[i]
            if not (cols & a or letters & b):
                yield from visit(r + 1, cols | a, letters | b, cells | (1 << i))

    yield from visit(0, 0, 0, 0)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def covers(n, lines, counter):
    index = [0] * (n * n)
    for j, m in enumerate(lines):
        if m.bit_count() != n or m < 0 or m.bit_length() > n * n:
            raise ValueError("cell set")
        for p in bits(m):
            index[p] |= 1 << j
    conflicts = []
    for m in lines:
        taken = 0
        for p in bits(m):
            taken |= index[p]
        conflicts.append(taken)

    def pack(free, available, chosen):
        counter[len(chosen)] += 1
        if not free:
            yield tuple(sorted(chosen))
            return
        smallest = len(lines) + 1
        for p in bits(free):
            possible = index[p] & available
            if not possible:
                return
            if possible.bit_count() < smallest:
                candidates = possible
                smallest = possible.bit_count()
        for j in bits(candidates):
            yield from pack(free ^ lines[j], available & ~conflicts[j], chosen + [j])

    yield from pack((1 << (n * n)) - 1, (1 << len(lines)) - 1, [])


def analyze(q):
    n = check([q] * 3)
    lines = list(transversals(q))
    degrees = [sum((v >> p) & 1 for v in lines) for p in range(n * n)]
    nodes = [0] * (n + 1)
    sol = list(covers(n, lines, nodes))
    pairs = sum(
        all((lines[i] & lines[j]).bit_count() == 1 for i in a for j in b)
        for a, b in combinations(sol, 2)
    )
    mates = []
    for partition in sol:
        w = [-1] * (n * n)
        for j in partition:
            cells = list(bits(lines[j]))
            for i in cells:
                w[i] = cells[0]
        if check([q, w, w]) != n or len(set(zip(q, w))) != n * n:
            raise ArithmeticError("invalid mate")
        mates.append(tuple(w))
    return (
        dict(
            lines=len(lines),
            degrees=[min(degrees), max(degrees)],
            nodes=nodes,
            resolutions=len(sol),
            compatible=pairs,
        ),
        mates,
    )


def profile(q):
    return analyze(q)[0]


def expand(seeds, depth):
    """Breadth-first in the graph with top-row symbol labels fixed. No quotient by isotopy."""
    squares = list(dict.fromkeys(seeds))
    if any(tuple(q[: check([q] * 3)]) != tuple(range(check([q] * 3))) for q in squares):
        raise ValueError("unlabelled row")
    distance = [0] * len(squares)
    records = []
    for i, q in enumerate(squares):
        if distance[i] > depth:
            break
        item, mates = analyze(q)
        for m in mates:
            if m not in squares:
                squares.append(m)
                distance.append(distance[i] + 1)
        item.update(depth=distance[i], adjacent=[squares.index(m) for m in mates])
        records.append(item)
    return squares, records
