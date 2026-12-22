"""Audit the finite witnesses without the C# search, including all two- and three-label changes."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import json

DATA = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
D = "0123456789"
BORDERS = (D, "0214367895", "0341275968")
R = range(10)


def check_grid(grid, border=None):
    assert len(grid) == 100
    for i in R:
        assert "".join(sorted(grid[i * 10 : i * 10 + 10])) == D
        assert "".join(sorted(grid[i::10])) == D
    if border:
        assert grid[:10] == D and grid[::10] == border


def score(x, y):
    return len(set(zip(x, y)))


def scores(triple):
    return [score(a, b) for a, b in combinations(triple, 2)]


def rename(grid):
    return "".join(str(grid[:10].index(c)) for c in grid)


def check_source(src):
    raw = DATA["raw"]
    for grid in raw:
        check_grid(grid)
    rows, cols = DATA["rows"], DATA["cols"]
    assert sorted(rows) == sorted(cols) == list(R)
    assert 10 * rows[0] + cols[0] == DATA["origin"]
    assert [
        rename("".join(q[10 * r + c] for r in rows for c in cols)) for q in raw
    ] == DATA["start"]
    if src:
        payload = src.read_bytes()
        assert sha256(payload).hexdigest() == DATA["sha256"]
        lines = payload.decode("ascii").splitlines()
        grids = [rename("".join(lines[i : i + 10])) for i in (1, 12, 23)]
        for q in grids:
            check_grid(q)
        assert scores(grids) == [100, 100, 91]
        assert [sum(u != v for u, v in zip(g, h)) for g, h in zip(grids, raw)] == DATA[
            "distance"
        ]


def check_cells():
    x, y = DATA["start"], DATA["end"]
    for triple in (x, y):
        assert len(triple) == 3
        for grid, border in zip(triple, BORDERS):
            check_grid(grid, border)
    masks = [
        "".join(sorted(set(a for a, b in zip(g, h) if a != b))) for g, h in zip(x, y)
    ]
    assert masks == ["04", "", "468"]
    assert [sum(a != b for a, b in zip(g, h)) for g, h in zip(x, y)] == [6, 0, 15]
    q = [scores([u[0], x[1], v[2]]) for v, u in product((x, y), repeat=2)]
    assert q == DATA["order00_10_01_11"]
    assert [min(s) for s in q] == [90, 88, 89, 90]
    print("AB AC BC", q)


def rows(grid, n):
    # Choose a separate permutation on each row. Each column must avoid
    # reusing a label. The C# code instead chooses positions per label.
    cur = list(grid)
    for S in combinations(D, n):
        rowpos = [[i for i in range(10 * r, 10 * r + 10) if grid[i] in S] for r in R]
        ops = []
        for seq in rowpos:
            variants = []
            for p in permutations(S):
                if any(
                    (i < 10 or i % 10 == 0) and grid[i] != z for i, z in zip(seq, p)
                ):
                    continue
                colmask = sum(1 << (10 * (i % 10) + int(z)) for i, z in zip(seq, p))
                diff = sum(
                    1 << S.index(grid[i]) for i, z in zip(seq, p) if z != grid[i]
                )
                variants.append((p, colmask, diff))
            ops.append((seq, variants))
        ops.sort(key=lambda e: len(e[1]))

        def visit(k, used, changed):
            if k == 10:
                if changed == (1 << n) - 1:
                    yield "".join(cur)
                return
            seq, variants = ops[k]
            for p, bits, delta in variants:
                if used & bits:
                    continue
                for i, z in zip(seq, p):
                    cur[i] = z
                yield from visit(k + 1, used | bits, changed | delta)

        yield from visit(0, 0, 0)
        cur = list(grid)


def small():
    x = DATA["start"]
    keep = {}
    for axis, g in enumerate(x):
        for n in (2, 3):
            for h in range(3):
                if h != axis:
                    keep[axis, h, n] = []
            for variant in rows(g, n):
                for h in range(3):
                    if h != axis and score(x[h], variant) >= 90:
                        keep[axis, h, n].append(variant)
    accepted = []
    for h in range(3):
        a, b = (h + 1) % 3, (h + 2) % 3
        receipt = DATA["double"][str(h)]
        for k in (2, 3):
            assert len(keep[a, h, k]) == receipt["left"][k]
            assert len(keep[b, h, k]) == receipt["right"][k]
        for n, m in [(2, 2), (3, 2), (2, 3), (3, 3)]:
            for u, v in product(keep[a, h, n], keep[b, h, m]):
                if score(u, v) >= 90:
                    q = x.copy()
                    q[a], q[b] = u, v
                    accepted.append(q)
    assert accepted == [DATA["end"]]
    print("two changed squares, at most three labels each: sole alternative confirmed")


def replay(path):
    summary = (path / "new.free.txt").read_text(encoding="utf-8-sig").splitlines()
    assert summary == DATA["single"]
    for i in range(3):
        lines = [
            s.split() for s in (path / f"new.{i}.6.6.txt").read_text().splitlines()
        ]
        assert {
            s[0]: list(map(int, s[1:]))
            for s in lines
            if s[0] in {"visited", "left", "right", "hist"}
        } == DATA["double"][str(i)]
        hits = [s[-3:] for s in lines if s[0] == "hit"]
        assert hits == [DATA["start"]] + ([DATA["end"]] if i == 1 else [])
    print("one- and two-square replay confirmed")


def scan(path):
    for k, counts in DATA["radius"].items():
        lines = (path / f"sweep2.10.{k},{k},{k}.txt").read_text().splitlines()
        assert lines[0].startswith("sizes ") and lines[-1].startswith("final ")
        assert list(map(int, lines[0].split()[1:] + lines[-1].split()[1:])) == counts
        if k == "14":
            assert (
                lines[-3].split() == DATA["start"] and lines[-2].split() == DATA["raw"]
            )
    print("three radius scans confirmed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    ap = ArgumentParser()
    for opt in ("source", "local", "scan", "frozen", "isolation"):
        ap.add_argument("--" + opt, type=Path)
    ap.add_argument("--small", action="store_true")
    args = ap.parse_args()
    check_source(args.source)
    check_cells()
    if args.small:
        small()
    if args.local:
        replay(args.local)
    if args.scan:
        scan(args.scan)
    if args.frozen:
        for shape, counts in DATA["frozen"].items():
            lines = (args.frozen / f"sweep2.10.{shape}.txt").read_text().splitlines()
            assert lines[0].startswith("sizes ") and lines[-1].startswith("final ")
            assert (
                list(map(int, lines[0].split()[1:] + lines[-1].split()[1:])) == counts
            )
            if shape == "14,0,9":
                assert (
                    lines[-3].split() == DATA["start"]
                    and lines[-2].split() == DATA["raw"]
                )
        assert DATA["frozen"]["14,0,9"][-1] == DATA["radius"]["14"][-1]
        print("frozen scans confirmed")
    if args.isolation:
        assert (args.isolation / "independent.txt").read_text(
            encoding="utf-8-sig"
        ).split() == ["1"] * 3
        print("independent isolation counts confirmed")
