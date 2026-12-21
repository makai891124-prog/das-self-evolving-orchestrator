"""Column-first intersection of constraints, independent of MateCheck and the C# row recursion."""

from .corners import *
from hashlib import sha256


def lines(a, b):
    if pairs(a, b) != 100:
        raise ValueError("not orthogonal")
    nxt = [
        (1 << (i // 10)) | (1 << (10 + a[i])) | (1 << (20 + b[i])) for i in range(100)
    ]

    def rec(col, free, mask):
        if col < 0:
            yield mask
            return
        choices = free & 1023
        while choices:
            m = choices & -choices
            choices -= m
            i = 10 * (m.bit_length() - 1) + col
            take = nxt[i]
            if take & free == take:
                yield from rec(col - 1, free ^ take, mask | (1 << i))

    yield from rec(9, (1 << 30) - 1, 0)


def graph():
    rows = (HERE / "squares.tsv").read_text().splitlines()
    sq = []
    edges = set()
    for i, row in enumerate(rows):
        q, *v = row.split()
        a = tuple(map(int, q))
        if check([a] * 3) != 10 or a[:10] != ID:
            raise ValueError("square")
        sq.append(a)
        for j in map(int, v):
            if not i < j < len(rows) or (i, j) in edges:
                raise ValueError("edge")
            edges.add((i, j))
    if len(set(sq)) != 5700 or len(edges) != 5697:
        raise ValueError("incomplete")
    return sq, sorted(edges)


def census(path):
    sq, edges = graph()
    compare = {}
    for row in path.read_text().splitlines():
        i, j, n = map(int, row.split(","))
        compare[i, j] = n
    if sorted(compare) != edges:
        raise ValueError("edge set")
    freq = Counter()
    packs = Counter()
    peak = []
    for t, (i, j) in enumerate(edges):
        found = list(lines(sq[i], sq[j]))
        n = len(found)
        if n != compare[i, j] or n != len(set(found)):
            raise ArithmeticError((i, j, n))
        k = max(
            m
            for m in range(n + 1)
            if any(
                all(not x & y for x, y in combinations(group, 2))
                for group in combinations(found, m)
            )
        )
        freq[n] += 1
        packs[k] += 1
        if n >= 3:
            peak.append(
                dict(
                    pair=[i, j],
                    common=[[p for p in range(100) if h >> p & 1] for h in found],
                )
            )
        if t % 1000 == 0:
            print(t, freq, packs, flush=True)
    nb = [set() for a in sq]
    for i, j in edges:
        nb[i].add(j)
        nb[j].add(i)
    report = scan(sq, nb)
    put(HERE / "corners.json", report)
    tests = []
    for w in report["wedges"]:
        a, b, c = map(lambda r: tuple(map(int, r)), w["digits"])
        tests.append([len(list(lines(a, x))) for x in (b, c)])
    result = dict(hist=freq, disjoint=packs, highest=peak, borders=tests)
    put(HERE / "common.json", result)
    print(result)


if __name__ == "__main__":
    census(Path(sys.argv[1]))
