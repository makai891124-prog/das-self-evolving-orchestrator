"""An empirical scheduler can delay a proof attempt. It never signs a receipt."""

from .boxes import *
from fractions import Fraction
from bisect import bisect_right
import sys


def index(book):
    # Compress each coordinate into elementary intervals and intersect their guard sets.
    result = {}
    for key, gs in book.items():
        planes = []
        for i in range(9):
            limits = [expand(g)[i] for g in gs]
            cuts = sorted(
                {0} | {z for a, b in limits for z in (a, b + 1) if z <= MAX[i]}
            )
            if len(cuts) > 1:
                masks = [
                    sum(1 << j for j, (a, b) in enumerate(limits) if a <= z <= b)
                    for z in cuts
                ]
                planes.append((i, cuts, masks))
        result[key] = sorted(planes, key=lambda r: len(r[1]))
    return result


def hit(table, key, p):
    if key not in table:
        return False
    keep = -1
    for i, cuts, masks in table[key]:
        keep &= masks[bisect_right(cuts, p[i]) - 1]
        if not keep:
            return False
    return True


def encode(key, p):
    return p + (key[2], e.hash_of(key[0]), e.hash_of(key[1]))


def split(rows, width):
    n = len(rows)
    yes = sum(y for _, y in rows)
    if yes == 0 or yes == n:
        return int(yes != 0)
    best = None
    for j in range(width):
        order = sorted((x[j], y) for x, y in rows)
        l = 0
        for m, (v, y) in enumerate(order[:-1], 1):
            l += y
            if v == order[m][0]:
                continue
            score = Fraction(l * (m - l), m) + Fraction(
                (yes - l) * (n - m - yes + l), n - m
            )
            cand = (score, j, v)
            if best is None or cand < best:
                best = cand
    if best is None:
        return 1
    _, j, v = best
    return [j, v] + [
        split([(x, y) for x, y in rows if (x[j] > v) == b], width) for b in (0, 1)
    ]


def predict(tree, x):
    while isinstance(tree, list):
        i, c, a, b = tree
        tree = b if x[i] > c else a
    return tree


def collisions(rows, width):
    seen = {}
    for x, y in rows:
        seen.setdefault(x[:width], set()).add(y)
    return sum(len(v) > 1 for v in seen.values())


def learn(cache):
    model = read(HERE / "model.json")
    table = index(loadbook(model["book"]))
    data = {}
    report = []
    tree = 1
    for tag, g, d in histories(cache):
        batch = {}
        for n, key, p, tail in examples(streams(g), d):
            # Ride past a refutation to learn when the NEW balance can settle.
            for m in model["tests"]:
                q = edit(p, m)
                for event in tail:
                    if hit(table, key, q):
                        break
                    yes = exact(key, q)
                    batch[encode(key, q)] = int(yes)
                    if yes:
                        break
                    q = step(key, q, event)[0]
        new = [(x, y) for x, y in batch.items() if x not in data]
        data.update(batch)
        rows = list(data.items())
        counts = [collisions(rows, i) for i in range(10, 13)]
        width = 10 + counts.index(0)
        report.append(
            dict(
                tag=tag,
                width=width,
                conflicts=counts,
                unseen=len(new),
                opportunities=sum(y for x, y in new),
                unnecessary=sum(predict(tree, x) > y for x, y in new),
                miss=sum(predict(tree, x) < y for x, y in new),
            )
        )
        print(report[-1], flush=True)
        tree = split(rows, width)
        if any(predict(tree, x) != y for x, y in rows):
            raise ValueError("fit")
    put(HERE / "schedule.json", dict(tree=tree, history=report, n=len(data)))


if __name__ == "__main__":
    learn(Path(sys.argv[1]))
