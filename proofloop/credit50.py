"""Separate outcome improvement from choosing WHEN to intervene.

After-test diagnostic only. Keep the two starts paired as a four-target
permutation unit and report the exact finite randomization distribution.
"""

from .option50 import blind as o
from collections import Counter, defaultdict
from itertools import permutations
from fractions import Fraction
import json

r = o.r
f = o.f


def exact(blocks):
    dist = Counter({0: 1})
    n = 0
    for key, block in sorted(blocks.items()):
        assert len(block) == 8
        mass = Counter()
        for p in permutations(range(4)):
            score = sum(
                block[h, p[j]][0] * block[h, j][1] for j in range(4) for h in (0, 1)
            )
            mass[score] += 1
        n += len(mass) > 1
        conv = Counter()
        for x, k in dist.items():
            for y, l in mass.items():
                conv[x + y] += k * l
        dist = conv
    obs = sum(a * b for block in blocks.values() for a, b in block.values())
    size = sum(dist.values())
    assert size == 24 ** len(blocks) and obs in dist
    mean = Fraction(sum(x * k for x, k in dist.items()), size)
    tail = Fraction(sum(k for x, k in dist.items() if x >= obs), size)
    return dict(
        score=obs,
        mean=str(mean),
        tail_ppm=round(tail * 1000000),
        blocks=len(blocks),
        active=n,
        minimum=min(dist),
        maximum=max(dist),
    )


def subgroup(rows):
    blocks = defaultdict(dict)
    counts = Counter()
    examples = {}

    def add(flag, label, z):
        if flag:
            examples.setdefault(label, z["id"])
        counts[label] += int(flag)

    comparisons = defaultdict(list)
    for z in rows:
        _, tag, k, i, j, _ = z["id"]
        y = z["y"]
        a = z["a"]
        p = z["pick"]
        original = "v50" not in p
        target = 3 if original else 5
        take = p["router"] == target
        ceiling = min(y[2], min(y[8:16]))
        goal = y[3] < ceiling
        opportunity = y[target] < ceiling
        outcome = y[p["router"]]
        if not original:
            assert p["router"] in (0, 5)
            blocks[tag, k[0], i][int(k[2]), j] = (
                int(take),
                (y[5] < y[0]) - (y[5] > y[0]),
            )
        for label, flag in dict(
            direct=take,
            full_possible=goal,
            full_obtained=goal and outcome <= y[3],
            same=goal and a[5] == a[3],
            joint=goal and y[3] < min(y[5], y[6]),
            joint_missed=goal and y[3] < min(y[5], y[6], outcome),
            possible=opportunity,
            captured=opportunity and take,
            kept_win=not take and y[0] < y[target],
            kept_loss=not take and y[0] > y[target],
            switched_loss=take and y[0] < y[target],
            switched_win=take and y[0] > y[target],
            unknown=opportunity and not z["improved"],
            same_ranking_point=a[3] == a[5],
            wrong_time=(y[0] < y[target] and take) or (y[target] < y[0] and not take),
        ).items():
            add(flag, label, z)
        for label, delta in dict(
            always=y[0] - y[target],
            update=y[2] - y[target],
            routing=y[0] - outcome,
            conditional=y[target] - outcome,
            paid=(y[2] - y[target]) * take,
            ablate=y[5] - y[3],
            pre=y[2] - y[6],
        ).items():
            comparisons[label].append(delta)
    return dict(
        n=len(rows),
        counts=dict(counts),
        vs={k: r.record(v) for k, v in comparisons.items()},
        first=examples,
        shuffle=exact(blocks) if blocks else None,
    )


def audit(home):
    ds = []
    model = f.read(home / "models.json")[-1]
    for z in r.load(home):
        for a in f.b.ARMS:
            item = z[a]
            ctrl = o.choose if home == o.HOME else f.choose
            assert ctrl(model, item["x"], item["a"][:8]) == item["pick"]
            assert item["improved"] == (item["x"][20] < item["x"][21])
            ds.append(item)
    sections = {}
    for bit, name in enumerate(("native", "mirror")):
        table = {}
        for i, arm in enumerate(f.b.ARMS):
            rows = [z for z in ds if int(z["id"][2][-1]) == bit and z["id"][-1] == i]
            table[arm] = subgroup(rows)
            table[arm]["batch"] = [
                subgroup([z for z in rows if z["id"][0] == j]) for j in (0, 1)
            ]
            table[arm]["domains"] = {
                t: subgroup([z for z in rows if z["id"][1] == t])
                for t in r.TAGS
                if not bit or t != "bbob"
            }
        sections[name] = table
    return sections


def run():
    return {h.name: audit(h) for h in (f.HERE, o.HOME)}


if __name__ == "__main__":
    d = run()
    f.put(r.ROOT / "credit50.json", d)
    for name, sec in d["option50"].items():
        for arm in f.b.ARMS:
            v = sec[arm]
            print(
                name,
                arm,
                v["counts"]["captured"],
                v["counts"]["possible"],
                v["shuffle"],
            )
