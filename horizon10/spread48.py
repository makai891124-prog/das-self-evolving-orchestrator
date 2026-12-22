"""Verify a relaxed search plateau by exhaustive, independent two-label cuts."""

import json
from collections import Counter
from pathlib import Path
from itertools import combinations, product
from .channel48 import FIRST, clauses

HERE = Path(__file__).parent
N = range(10)
PAIRS = list(combinations(range(5), 2))


def array(s):
    z = [tuple(map(int, s[t : t + 5])) for t in range(0, len(s), 5)]
    header = [(0, c, c, c, c) for c in N] + [
        (r, 0, *(int(f[r]) for f in FIRST)) for r in range(1, 10)
    ]
    assert len(z) == 100 and z[:19] == header
    assert all(sorted(col) == [x for x in N for _ in N] for col in zip(*z))
    return z


def vector(z):
    return [100 - len({(r[i], r[j]) for r in z}) for i, j in PAIRS]


def flex(z, d, p, q):
    # Count subsets on free positions. Each different secondary symbol in
    # a projection contributes one pair for free and another iff split.
    selected = [i for i, x in enumerate(z) if x[d] in (p, q)]
    assert len(selected) == 20
    need = 10 - sum(z[i][d] == q for i in selected if i < 19)
    free = [i for i in selected if i >= 19]
    old = sum(1 << j for j, i in enumerate(free) if z[i][d] == q)
    flags = []
    for k in range(5):
        if k == d:
            continue
        for a in N:
            group = [i for i in selected if z[i][k] == a]
            pinned = {z[i][d] for i in group if i < 19}
            if len(group) < 2 or len(pinned) == 2:
                continue
            bits = sum(1 << j for j, i in enumerate(free) if i in group)
            if bits:
                if p not in pinned:
                    flags.append((bits, bits))
                if q not in pinned:
                    flags.append((bits, 0))

    # Unsatisfied tests are the terms that can be removed by an improving cut.
    def cost(mask):
        return sum(mask & m == v for m, v in flags)

    target = cost(old)
    if not target:
        return True
    # Explicitly visit all free assignments with the right inventory.
    for ids in combinations(range(len(free)), need):
        b = sum(1 << i for i in ids)
        bad = 0
        for m, v in flags:
            if b & m == v:
                bad += 1
                if bad >= target:
                    break
        if bad < target:
            return False
    return True


def run():
    obs = json.loads((HERE / "array48.json").read_bytes())
    assert sum(vector(array(obs["probe"]))) == 23
    answers = []
    for s in sorted(set(obs["states"].values())):
        z = array(s)
        assert sum(vector(z)) == 19 and vector(z) in (
            [0, 3, 0, 0, 2, 0, 0, 10, 4, 0],
            [0, 5, 0, 0, 2, 0, 0, 7, 5, 0],
        )
        answers.append(
            sum(not flex(z, d, p, q) for d in range(5) for p, q in combinations(N, 2))
        )
    assert not any(answers)
    # 3 Latin arrays and 3 row lookup arrays have 3*100 one-hot
    # groups each. There are 60 boundary units and 30000 channels.
    assert sum(1 for _ in clauses()) == 6 * 300 * 46 + 60 + 30000
    return answers


if __name__ == "__main__":
    print("Strictly improving two-label cuts", run())
