"""What must be learned before committing? Exact trees with two priced query types."""

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product, chain
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
# ab as a binary number, then r, in memory45 trial order.
AB = (3, 0, 0, 1, 2, 2, 3, 0, 0)
R = (0, 1, 0, 0, 1, 0, 1, 0, 1)
MODES = ("one_turn", "free")


def trim(points):
    result = []
    for p in sorted(set(points)):
        if not result or p[1] < result[-1][1]:
            result.append(p)
    return tuple(result)


def combine(*args):
    return trim((sum(p[0] for p in z), sum(p[1] for p in z)) for z in product(*args))


def envelope(results, base):
    # Exact lower envelope at all nonnegative relative archive prices.
    frontier = trim(chain.from_iterable(results.values()))
    rows = []
    for h, p in reversed(frontier):
        slope = Fraction(0)
        while rows:
            old = rows[-1]
            slope = Fraction(p - base - old["extra"], old["history"] - h)
            if slope > Fraction(old["from"]):
                break
            rows.pop()
        rows.append(
            {
                "from": str(slope),
                "history": h,
                "extra": p - base,
                "codes": [code for code in results if (h, p) in results[code]],
            }
        )
    return rows


def solve(a, b, d):
    A, B, D = (1 << a) - 1, (1 << b) - 1, ((1 << d) - 1) << a
    allowed = (A, B, B, A, D, B, A, B, B)
    # With the archive already known, k choices take at most k-1 probes.
    base = sum(512 - (1024 >> s.bit_count()) for s in allowed)

    @lru_cache(None)
    def dp(group, yes, no, mode):
        # A node represents the full Cartesian product of the remaining
        # histories and all 8-bit requests consistent with earlier probes.
        common = A | D
        active = 0
        mass = len(group) << (8 - (yes | no).bit_count())
        for j in group:
            s = allowed[j]
            unseen = s & ~(yes | no)
            active |= unseen
            if s & yes:
                safe = s & yes
            elif not unseen:
                safe = s
            elif unseen.bit_count() == 1:
                safe = unseen
            else:
                safe = 0
            common &= safe
        if common:
            return ((0, 0),)
        points = []
        if mode != "P":
            # HP allows history then priorities. PH allows the reverse order.
            # After crossing to the second type no return is allowed in these modes.
            nxt = "H" if mode == "PH" else mode
            for field in (1, 2):
                x = tuple(j for j in group if not AB[j] & field)
                y = tuple(j for j in group if AB[j] & field)
                if x and y:
                    choices = combine(dp(x, yes, no, nxt), dp(y, yes, no, nxt))
                    points.extend((h + mass, p) for h, p in choices)
        if mode != "H":
            nxt = "P" if mode == "HP" else mode
            while active:
                v = active & -active
                active ^= v
                choices = combine(
                    dp(group, yes | v, no, nxt), dp(group, yes, no | v, nxt)
                )
                points.extend((h, p + mass) for h, p in choices)
        return trim(points)

    trees = {m: {} for m in MODES}
    for code in range(16):
        cells = {}
        for i in range(9):
            cells.setdefault((R[i], (code >> AB[i]) & 1), []).append(i)
        groups = list(map(tuple, cells.values()))
        trees["free"][code] = combine(*(dp(g, 0, 0, "free") for g in groups))
        # The direction may be chosen independently in each initial cell.
        trees["one_turn"][code] = combine(
            *(trim(dp(g, 0, 0, "HP") + dp(g, 0, 0, "PH")) for g in groups)
        )
    dp.cache_clear()
    out = {m: envelope(trees[m], base) for m in MODES}
    return dict(sizes=[a, b, d], known=base, **out)


def value(rows, price):
    return min(price * r["history"] + r["extra"] for r in rows)


def intervals(rec):
    cuts = sorted({Fraction(row["from"]) for mode in MODES for row in rec[mode]})

    def better(p):
        return value(rec["free"], p) < value(rec["one_turn"], p)

    out = []
    for x, y in zip(cuts, cuts[1:]):
        if better((x + y) / 2):
            if out and better(x):
                out[-1][1] = str(y)
            else:
                out.append([str(x), str(y)])
    assert not better(cuts[-1] + 1)
    return out


def main():
    source = json.loads((ROOT / "merge46.json").read_bytes())
    prototypes = {}
    for panel in source["panels"].values():
        counts = Counter()
        for pool, a, b, d, _, _ in panel["profiles"]:
            assert b and d and not b & ~a and not a & d and not (a | d) & ~pool
            counts[(a.bit_count(), b.bit_count(), d.bit_count())] += 1
        if prototypes:
            assert counts == prototypes
        prototypes = counts
    rows = []
    for (a, b, d), count in sorted(prototypes.items()):
        rec = solve(a, b, d)
        rec.update(pools=count, strict=intervals(rec))
        rows.append(rec)
        if rec["strict"]:
            print((a, b, d), count, rec["strict"], flush=True)
    print(
        "profiles",
        sum(prototypes.values()),
        "strict benefit of switching twice",
        sum(r["pools"] for r in rows if r["strict"]),
    )
    path = ROOT / "probe47.json"
    if path.exists():
        assert rows == json.loads(path.read_bytes())
    else:
        path.write_text(json.dumps(rows, indent=1) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
