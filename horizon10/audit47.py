"""Check the price curves independently by classifying the 2,304 examples directly."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
# a,b,r, type of complete-history fourth insertion.
TABLE = [
    (1, 1, 0, "A"),
    (0, 0, 1, "B"),
    (0, 0, 0, "B"),
    (0, 1, 0, "A"),
    (1, 0, 1, "D"),
    (1, 0, 0, "B"),
    (1, 1, 1, "A"),
    (0, 0, 0, "B"),
    (0, 0, 1, "B"),
]


def query_masks(a, b, d):
    # The independent classifier keeps the original 8 terminals, including
    # irrelevant items. Its "labels" are all acceptable insertions, not just one.
    sets = dict(A=a, B=b, D=d)
    allow = [0] * 8
    mask = [0] * 10
    for i, (u, v, r, z) in enumerate(TABLE):
        for request in range(256):
            bit = 1 << (256 * i + request)
            K = (sets[z] & request) or sets[z]
            for j in range(8):
                if K & (1 << j):
                    allow[j] |= bit
                if request & (1 << j):
                    mask[j] |= bit
            if u:
                mask[8] |= bit
            if v:
                mask[9] |= bit
    return mask, allow


def lower(record, a, b, d):
    mask, allow = query_masks(a, b, d)
    known = 0
    for _, _, _, letter in TABLE:
        relevant = [i for i in range(8) if dict(A=a, B=b, D=d)[letter] >> i & 1]
        for req in range(256):
            for j in relevant[:-1]:
                known += 1
                if req >> j & 1:
                    break
    assert known == record["known"]

    for mode in ("free", "one_turn"):
        pieces = record[mode]
        cuts = [Fraction(p["from"]) for p in pieces]
        assert cuts == sorted(set(cuts)) and cuts[0] == 0
        # Endpoints, one strict interior price per segment and archive-only.
        checks = []
        for i, p in enumerate(cuts):
            checks.extend([p, (p + cuts[i + 1]) / 2 if i + 1 < len(cuts) else p + 1])
        weights = [(p.numerator, p.denominator) for p in checks] + [(1, 0)]
        inf = 10**9
        empty = (0,) * len(weights)

        @lru_cache(None)
        def tree(s, last, turns):
            if any(s & c == s for c in allow):
                return empty
            best = (inf,) * len(weights)
            for kind in (0, 1):
                # 0 archive field, 1 request membership
                used = turns + int(last >= 0 and kind != last)
                if used > 1:
                    continue
                for j in range(8, 10) if kind == 0 else range(8):
                    left = s & mask[j]
                    if left == 0 or left == s:
                        continue
                    state = (kind, used) if mode == "one_turn" else (-1, 0)
                    x = tree(left, *state)
                    if x[0] == inf:
                        continue
                    y = tree(s ^ left, *state)
                    if y[0] == inf:
                        continue
                    n = s.bit_count()
                    best = tuple(
                        min(v, i + j1 + n * w[kind])
                        for v, i, j1, w in zip(best, x, y, weights)
                    )
            return best

        table = []
        for c in range(16):
            cells = {}
            for i, (u, v, r, _) in enumerate(TABLE):
                k = (r, c >> (u * 2 + v) & 1)
                cells[k] = cells.get(k, 0) | (((1 << 256) - 1) << (256 * i))
            table.append(
                [sum(y) for y in zip(*(tree(s, -1, 0) for s in cells.values()))]
            )
        tree.cache_clear()
        for j, (num, den) in enumerate(weights):
            expected = min(
                num * p["history"] + den * (known + p["extra"]) for p in pieces
            )
            assert expected == min(v[j] for v in table)
        for i, p in enumerate(pieces):
            for j in [2 * i, 2 * i + 1, 2 * i + 2]:
                num, den = weights[j]
                assert min(v[j] for v in table) == num * p["history"] + den * (
                    known + p["extra"]
                )
            j = 2 * i + 1
            assert p["codes"] == [
                c for c, v in enumerate(table) if v[j] == min(x[j] for x in table)
            ]


def replay(record, a, b, d):
    # Explicit, short controllers. A query is recorded exactly where it occurs.
    from itertools import product

    def slots(mask):
        return [v for v in range(8) if mask & (1 << v)]

    A, B, D, X = map(slots, (a, b, d, a - b))
    policies = [(10, 0, 0)]
    if X:
        policies.extend((4, x, y) for x, y in product(range(3), repeat=2))
        policies.extend((1, x, 0) for x in range(3))
    else:
        policies.append((4, 0, 0))

    def run(code, early, late, u, v, r, req):
        trace = []

        def history(bit):
            trace.append("H")
            return bit

        def probe(slot):
            trace.append("P")
            return req >> slot & 1

        def select(actions):
            for k in actions[:-1]:
                if probe(k):
                    return k
            return actions[-1]

        def choose():
            # Each branch before history() uses only the retained bit and r.
            bit = (code >> (2 * u + v)) & 1
            if code == 10:
                if bit:
                    return select(A)
                return select(D if r and history(u) else B)
            if code == 1:
                if bit:
                    return select(B)
                if r:
                    return select(A if history(v) else D)
            elif bit:
                return select(D if r else B)
            if not X:
                return select(B)
            phase = late if r else early
            for k in B[:-1] if phase == 0 else B:
                if probe(k):
                    return k
            if phase == 0:
                return select(B[-1:] + X) if history(v) else B[-1]
            if phase == 1:
                return select(X) if history(v) else B[0]
            for k in X:
                if probe(k):
                    return k if history(v) else B[0]
            return B[0]

        action = choose()
        return action, trace

    witnesses = set()
    for code, early, late in policies:
        H = P = depth = 0
        for u, v, r, z in TABLE:
            for req in range(256):
                item, trace = run(code, early, late, u, v, r, req)
                legal = dict(A=a, B=b, D=d)[z]
                assert (1 << item) & ((legal & req) or legal)
                H += trace.count("H")
                P += trace.count("P")
                depth = max(depth, sum(i != j for i, j in zip(trace, trace[1:])))
                assert trace.count("H") <= 1
        witnesses.add(("free", H, P - record["known"]))
        if depth <= 1:
            witnesses.add(("one_turn", H, P - record["known"]))
    for mode in ("one_turn", "free"):
        for row in record[mode]:
            assert (mode, row["history"], row["extra"]) in witnesses, (
                record,
                row,
                mode,
                witnesses,
            )


def main():
    # First re-check the reduction to (A,B,D) from the finite score panels.
    from .audit46 import main as recheck_geometry

    recheck_geometry()
    source = json.loads((ROOT / "merge46.json").read_bytes())
    raw = json.loads((ROOT / "probe47.json").read_bytes())
    records = {tuple(x["sizes"]): x for x in raw}
    assert len(records) == len(raw) == 20
    for name, panel in source["panels"].items():
        counts = Counter()
        for k, a, b, d, _, _ in panel["profiles"]:
            s = tuple(q.bit_count() for q in (a, b, d))
            assert (a & b) == b and a & d == 0
            counts[s] += 1
            if name == "334" and counts[s] == 1:
                rec = records[s]
                lower(rec, a, b, d)
                replay(rec, a, b, d)

                # All reported strict regions have been checked at every joint
                # breakpoint, so no hidden interval can intervene between them.
                def gap(n, m):
                    def cost(mode):
                        return min(n * p["history"] + m * p["extra"] for p in rec[mode])

                    return cost("one_turn") - cost("free")

                expected = {(4, 2): [["8/5", "14/3"]], (4, 3): [["0", "4/3"]]}.get(
                    s[:2], []
                )
                assert rec["strict"] == expected
                cuts = {
                    Fraction(p["from"])
                    for mode in ("one_turn", "free")
                    for p in rec[mode]
                }
                assert all(Fraction(v) in cuts for pair in expected for v in pair)
                points = sorted(cuts)
                for price in (
                    points
                    + [(p + q) / 2 for p, q in zip(points, points[1:])]
                    + [points[-1] + 1]
                ):
                    value = gap(price.numerator, price.denominator)
                    assert value >= 0 and (value > 0) == any(
                        Fraction(x) < price < Fraction(y) for x, y in expected
                    )
                assert gap(1, 0) == 0
                print("verified", s, expected, flush=True)
        assert counts == {k: v["pools"] for k, v in records.items()}
        assert sum(v for k, v in counts.items() if records[k]["strict"]) == 7
    print("all finite price certificates and explicit controllers verified")


if __name__ == "__main__":
    main()
