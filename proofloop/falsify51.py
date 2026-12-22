"""Independent accounting for branches, late knowledge and physical points."""

from .renew51 import challenge as q
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import permutations
import sys

r, t = q.r, q.t


def matched(rows):
    # Additional post-hoc control. Preserve the number of actual changes in
    # each of positions 53 and 54 relative to v49c, for each start separately.
    blocks = defaultdict(dict)
    for z in rows:
        _, tag, k, i, j, _ = z["id"]
        blocks[tag, k[0], i][int(k[2]), j] = z
    mass = Counter({0: 1})
    changes = 0

    def signature(group, h, p):
        first = second = 0
        for j, l in enumerate(p):
            a = group[h, l]["actual"]
            m = group[h, j]["alias"]
            first += m[0] != m[a // 7]
            second += m[3] != m[3 + a]
        return first, second

    for g in blocks.values():

        def key(p):
            return tuple(signature(g, h, p) for h in (0, 1))

        target = key(range(4))
        weights = Counter()
        for p in permutations(range(4)):
            if key(p) != target:
                continue
            weights[
                sum(
                    r.score(g[h, j]["y"][g[h, p[j]]["actual"]], g[h, j]["y"][0])
                    for j in range(4)
                    for h in (0, 1)
                )
            ] += 1
        changes += len(weights) > 1
        conv = Counter()
        for x, n in mass.items():
            for y, m in weights.items():
                conv[x + y] += n * m
        mass = conv
    obs = sum(r.score(z["y"][z["actual"]], z["y"][0]) for z in rows)
    total = sum(mass.values())
    assert obs in mass
    return dict(
        changeable=changes,
        net=obs,
        expected=str(Fraction(sum(x * n for x, n in mass.items()), total)),
        ppm=round(
            1000000 * Fraction(sum(n for x, n in mass.items() if x >= obs), total)
        ),
    )


def row(z, p):
    y = z["y"]
    cost = z["stage"]
    alias = z["alias"]
    i = p // 7
    a = y[p]
    original = min(y[:7] + z["old"])
    bridge = any(
        cost[u] > cost[0] and min(y[7 * u : 7 * u + 7]) < original for u in (1, 2)
    )
    lost = cost[i] > cost[0]
    joint = y[2] < min(z["old"] + y[1:2] + y[3:5])
    target = min(y)
    winners = [j for j, v in enumerate(y) if v == target]
    physical = {(alias[j // 7], alias[3 + j]) for j in winners}
    rare = (
        len(winners) == 1
        and target < min(z["old"])
        and (cost[winners[0] // 7] > cost[0] or winners[0] % 7 == 2)
    )
    # A strict first-step loss and a final record relative to all default options
    # require a useful second point, even under best-so-far retention.
    bridge_win = lost and a < original
    if bridge_win:
        assert a < cost[i] and bridge
    tests = dict(
        upper=a < original,
        opened=min(y[7:]) < original,
        unique_pair=len(physical) == 1,
        unique_program=len(winners) == 1,
        strict=a < min(original, min(cost)),
        direct=cost[i] < original and a == cost[i],
        loss=lost,
        reversal=lost and a < y[0],
        harm=lost and a > y[0],
        bridge=bridge,
        bridge_hit=bridge_win,
        multi=bridge
        and len(
            {
                alias[j + 3]
                for j, v in enumerate(y)
                if v < original and cost[j // 7] > cost[0]
            }
        )
        >= 2,
        rare=rare,
        caught=rare and p in winners,
        default_joint=joint,
        default_caught=joint and a <= y[2],
        aligned=joint and y[2] < min(y[7:]),
        aligned_hit=joint and y[2] < min(y[7:]) and p == 2,
        hit_and_needed=bridge_win and y[7 * i + 3] > a,
        # If walking or saving is fixed, the other first-stage options
        # and all already purchased results are held unchanged.
        refresh=cost[i] < z["initial"],
        tied=cost[i] == z["initial"] and z["late"][i][2] == 0,
    )
    compare = dict(
        v49=y[0],
        v50=y[int(z["root"][4] <= 0)],
        original=y[z["actual"]],
        pre_at_probe=y[7 * i + 3],
        walk_at_probe=y[7 * i + 5],
        joint_at_probe=y[7 * i + 2],
        anchor_at_probe=y[7 * i + 1],
        switch_strict=y[7 * i + (5 if cost[i] < z["initial"] else 3)],
        read_at_probe=y[7 * i + 6],
    )
    return tests, {k: r.score(a, v) for k, v in compare.items()}


def measures(g, model):
    records = [row(z, t.pick(model, z)) for z in g]
    return dict(
        counts={k: sum(x[k] for x, _ in records) for k in records[0][0]},
        vs={k: r.wl(x[k] for _, x in records) for k in records[0][1]},
        losses={
            k: r.wl(x[k] for a, x in records if a["loss"])
            for k in ("pre_at_probe", "walk_at_probe", "joint_at_probe", "v49")
        },
        examples={
            k: [z["id"] for z, (a, _) in zip(g, records) if a[k]][:3]
            for k in ("aligned", "hit_and_needed", "bridge_hit", "rare", "caught")
        },
    )


def run():
    result = {}
    for home in (t.HOME, q.HOME):
        data = r.load(home)
        log = t.read(home / ("models.json" if home == t.HOME else "candidates.json"))[
            -1
        ]
        active = log["models"][log["selected"]]
        candidates = {"actual": active}
        if home == q.HOME:
            assert active == t.read(home / "models.json")[-1]["models"][log["selected"]]
            candidates.update(
                {k: v for k, v in log["models"].items() if k.startswith("exception")}
            )
        table = {}
        for bit, name in enumerate(("native", "mirror")):
            group = {}
            for h, arm in enumerate(t.ARMS):
                g = [z for z in data if z["id"][-1] == h and int(z["id"][2][-1]) == bit]
                for z in g:
                    assert t.pick(active, z) == z["actual"]
                group[arm] = {k: measures(g, v) for k, v in candidates.items()}
                group[arm]["matched"] = matched(g)
            table[name] = group
        result[home.name] = table
    return result


if __name__ == "__main__":
    s = run()
    t.put(r.ROOT / "falsify51.json", s)
    for k, d in s.items():
        print(
            k, d["native"]["main"]["matched"], d["native"]["main"]["actual"]["counts"]
        )
