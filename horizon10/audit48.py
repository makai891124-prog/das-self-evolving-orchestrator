"""Independent integer-price and column-permutation audit of the fixed pair."""

from collections import Counter
from itertools import permutations, combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
# A suggested integer price per cell. Correctness works for *any* such array.
SCALE = 100000
PRICES = [
    200000,
    200000,
    200000,
    200000,
    200000,
    200000,
    200000,
    200000,
    200000,
    200000,
    200000,
    156951,
    158206,
    86773,
    112791,
    63280,
    200000,
    116789,
    158514,
    185483,
    200000,
    190140,
    182204,
    138915,
    164031,
    118760,
    200000,
    104091,
    198754,
    200000,
    200000,
    -112366,
    -158545,
    -200000,
    -200000,
    -200000,
    -141337,
    -200000,
    -132494,
    -133401,
    200000,
    -133367,
    -200000,
    -154293,
    -151645,
    -187529,
    -112013,
    -200000,
    -200000,
    -144484,
    200000,
    -70609,
    -161400,
    -171613,
    -164234,
    -164926,
    -170628,
    -200000,
    -100826,
    -103953,
    200000,
    200000,
    138789,
    134594,
    148208,
    112324,
    169452,
    -20539,
    200000,
    192960,
    200000,
    157195,
    112899,
    54758,
    17316,
    27326,
    147343,
    71059,
    122997,
    94474,
    200000,
    -66073,
    -169234,
    -169720,
    -165586,
    -192145,
    -143041,
    -191504,
    -200000,
    -107581,
    200000,
    -81262,
    -139503,
    -121143,
    -200000,
    -193455,
    -93422,
    -175232,
    -104648,
    -81659,
]
ID = range(10)


def lines(s, b, c):
    free = [i for i in ID if i not in (0, s)]
    fixed = () if s == 0 else (10 * s,)
    for seq in permutations(free):
        v = (s,) + fixed + tuple(10 * i + j for i, j in zip(seq, free))
        cost = 20 - len({b[i] for i in v}) - len({c[i] for i in v})
        mask = sum(1 << i for i in v)
        price = sum(PRICES[i] for i in v)
        yield cost * SCALE - price, mask


def pack(groups, cutoff):
    slack = cutoff * SCALE - sum(PRICES)
    data = {s: [] for s in groups}
    for s, opts in groups.items():
        low = min(opts)[0]
        slack -= low
        data[s] = [(fee - low, m) for fee, m in opts]
    rows = [(s, sorted((d, m) for d, m in data[s] if d <= slack)) for s in groups]
    rows.sort(key=lambda x: len(x[1]))
    count = 0
    found = Counter()

    def dfs(left, occupied, funds):
        nonlocal count
        count += 1
        if not left:
            assert not funds % SCALE
            found[str(300 - cutoff + funds // SCALE)] += 1
            return
        need = 0
        chosen = None
        high = -1
        for i, (s, G) in enumerate(left):
            for j, (fee, bits) in enumerate(G):
                if fee + need > funds:
                    return
                if not occupied & bits:
                    break
            else:
                return
            need += fee
            if j > high:
                chosen = (i, j, fee)
                high = j
        i, j, base = chosen
        G = left[i][1]
        end = left[:i] + left[i + 1 :]
        limit = funds - need + base
        while j < len(G):
            fee, bits = G[j]
            if fee > limit:
                break
            if not occupied & bits:
                dfs(end, occupied | bits, funds - fee)
            j += 1

    dfs(rows, 0, slack)
    return count, found


def main():
    old = json.loads((ROOT / "border48.json").read_bytes())
    start = tuple(map(int, old["before"]))
    borders = ["0123456789", "0214367895", "0341275968"]
    scores = {"276": [88, 88, 100], "277": [86, 91, 100], "278": [84, 94, 100]}
    repairs = {"276": set(), "277": {8}, "278": {0, 1}}
    force = {i for i in ID if start[10 * i] != i}
    assert sorted(force) == old["mandatory"]
    for s in scores:
        sample = old["witnesses"][s]
        assert sample[1:] == old["witnesses"]["278"][1:]
        for p, q in enumerate(sample):
            assert len(q) == 100 and q[:10] == borders[0] and q[::10] == borders[p]
            assert all(
                sorted(q[10 * i : 10 * i + 10]) == sorted(q[i::10]) == list(borders[0])
                for i in ID
            )
        assert {
            start[i] for i, k in enumerate(sample[0]) if int(k) != start[i]
        } == force | repairs[s]
        assert [len(set(zip(x, y))) for x, y in combinations(sample, 2)] == scores[s]
    b, c = [tuple(map(int, x)) for x in old["witnesses"]["278"][1:]]
    full = {s: list(lines(s, b, c)) for s in ID}
    assert sum(map(len, full.values())) == 725760
    bound = sum(PRICES) + sum(min(row)[0] for row in full.values())
    print("integer dual before packing", bound, "/", SCALE, flush=True)
    assert bound == 1779401
    cells = {i: sum(1 << j for j, v in enumerate(start) if v == i) for i in ID}
    fixed = {
        i: [(fee, m) for fee, m in full[i] if m == cells[i]] for i in set(ID) - force
    }
    assert all(len(x) == 1 for x in fixed.values())
    records = old["freed"]
    assert [row["extra"] for row in records] == [
        list(s) for k in (0, 1, 2, 6) for s in combinations(sorted(set(ID) - force), k)
    ]
    for row in records:
        active = force | set(row["extra"])
        allowed = sum(cells[s] for s in active)
        opts = {
            s: (
                [(fee, m) for fee, m in full[s] if m & allowed == m]
                if s in active
                else fixed[s]
            )
            for s in ID
        }
        assert sum(len(opts[z]) for z in active) == row["lines"]
        target = 22 if len(active) == 10 else 24
        assert 300 - target == row["floor"]
        count, found = pack(opts, target)
        assert dict(found) == row["histogram"]
        print(
            "released",
            sorted(active),
            "nodes",
            count,
            "histogram",
            dict(found),
            flush=True,
        )


if __name__ == "__main__":
    main()
