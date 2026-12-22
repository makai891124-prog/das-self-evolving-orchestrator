"""Audit both physical purchases and action-count preserving refutations."""

from .timing51 import blind as t
from itertools import permutations
from collections import defaultdict, Counter
from fractions import Fraction
from pathlib import Path
import json, sys

TAGS = list(t.panel.SIZES)
ROOT = t.HOME.parent
read, put = t.read, t.put


def load(folder, verify=False):
    rows = []
    hashes = {}
    stage = 4 if folder == t.HOME else 6
    size = 4 if stage == 4 else 3
    for tag in TAGS:
        for batch in (0, 1):
            doc = read(folder / f"{tag}{batch}.json")
            for k, g in doc.items():
                assert len(g) == size * 4
                hashes[tag, k] = t.digest(g)
                for j, r in enumerate(g):
                    for a, arm in enumerate(t.ARMS):
                        z = r[arm]
                        assert z["id"] == [stage + batch, tag, k, j // 4, j % 4, a]
                        rows.append(z)
    if verify:
        logs = read(folder / "remote.json")
        fingerprints = [row for g in logs.values() for row in g]
        assert len(hashes) == len(fingerprints) == 116
        assert {(k1, k2): h for k1, k2, h in fingerprints} == hashes
    return rows


def score(a, b):
    return (a < b) - (a > b)


def wl(ds):
    ds = list(ds)
    return [ds.count(1), ds.count(0), ds.count(-1)]


def check(z, live):
    y, m, s = z["y"], z["alias"], z["stage"]
    assert len(y) == 21 and len(s) == 3 and len(m) == 24 and len(z["old"]) == 8
    assert m == t.f.alias(m) and len(set(m)) <= z["calls"] <= len(set(m)) + 8
    assert len(z["references"]) == 4
    assert all(max(y[7 * i : 7 * i + 7]) <= s[i] <= z["initial"] for i in range(3))
    assert all(m[i] not in m[3 + 7 * i : 10 + 7 * i] for i in range(3))
    for i in range(3):
        for j in range(i):
            if m[i] == m[j]:
                assert s[i] == s[j] and z["late"][i] == z["late"][j]
                assert y[7 * i : 7 * i + 7] == y[7 * j : 7 * j + 7]
        for u in range(7):
            for v in range(u):
                j = i * 7
                if m[3 + j + u] == m[3 + j + v]:
                    assert y[j + u] == y[j + v]
    assert y[6] == z["old"][0] and y[0] == z["old"][int(z["root"][11] <= 0)]
    assert z["actual"] == t.pick(live, z)


def diagnostics(z, models, key):
    live = models[key]
    check(z, live)
    y = z["y"]
    p = z["actual"]
    i = p // 7
    out = y[p]
    s = z["stage"]
    m = z["alias"]
    best = min(y[:7] + z["old"])
    alts = {k: y[t.pick(u, z)] for k, u in models.items() if k != key}
    alts.update(
        v49=y[0],
        v50=y[int(z["root"][4] <= 0)],
        anchor=y[1],
        joint=y[2],
        pre=y[3],
        read=y[6],
        always_walk=y[5],
        same_last=y[p % 7],
    )
    alts.update(zip(t.b.REFERENCES, z["references"]))
    lost = s[i] > s[0]
    needed = y[2] < min(z["old"] + y[1:2] + y[3:5])
    new = min(y[7:]) < best
    bridge = any(s[j] > s[0] and min(y[7 * j : 7 * j + 7]) < best for j in (1, 2))
    late = [t.decision(u, x) for u, x in zip(live["late"], z["late"])]
    switches = {k: score(out, r) for k, r in alts.items()}
    return dict(
        id=z["id"],
        arm=i,
        action=p,
        vs=switches,
        late=late,
        merit=[score(a, y[0]) for a in y],
        paid=lost,
        afford=lost and out < y[0],
        held=not i and min(y[7:]) > out,
        spent=lost and out > y[0],
        damage=out > y[0],
        gained=out < y[0],
        changed=m[i] != m[0],
        expanded=new,
        collected=out < best,
        bridge=bridge,
        realized=lost and out < best,
        joint_possible=needed,
        joint_hit=needed and out <= y[2],
        joint_unique=needed and y[2] < min(y[7:]),
        joint_picked=needed and p == 2,
        missed=out > min(y),
        calls=z["calls"],
    )


def stats(group):
    v = {k: wl(row["vs"][k] for row in group) for k in group[0]["vs"]}
    keys = "paid afford held spent damage gained changed expanded collected bridge realized joint_possible joint_hit joint_unique joint_picked missed calls".split()
    return dict(
        n=len(group),
        vs=v,
        counts={k: sum(row[k] for row in group) for k in keys},
        paths=[sum(row["action"] == j for row in group) for j in range(21)],
    )


def shuffled(rows, kind):
    by = defaultdict(dict)
    for z in rows:
        _, tag, key, i, j, _ = z["id"]
        by[tag, key[0], i][int(key[2]), j] = z
    mass = Counter({0: 1})
    variable = 0

    def test(row, donor):
        a = donor["action"]
        if kind == "early":
            a = a // 7 * 7 + row["late"][a // 7]
        if kind == "late":
            a = row["arm"] * 7 + donor["late"][row["arm"]]
        return row["merit"][a]

    for block in by.values():
        assert len(block) == 8
        weights = Counter(
            sum(test(block[h, j], block[h, p[j]]) for h in range(2) for j in range(4))
            for p in permutations(range(4))
        )
        variable += len(weights) > 1
        product = Counter()
        for x, n in mass.items():
            for y, w in weights.items():
                product[x + y] += n * w
        mass = product
    obs = sum(r["vs"]["v49"] for r in rows)
    size = sum(mass.values())
    assert size == 24 ** len(by) and obs in mass
    tail = Fraction(sum(k for z, k in mass.items() if z >= obs), size)
    mu = Fraction(sum(z * k for z, k in mass.items()), size)
    return dict(
        groups=len(by),
        variable=variable,
        observed=obs,
        expected=str(mu),
        excess=str(obs - mu),
        tail_ppm=round(tail * 1000000),
        passes=tail < Fraction(1, 20),
    )


def section(group):
    s = stats(group)
    s["swap"] = {k: shuffled(group, k) for k in ("both", "early", "late")}
    s["batch"] = []
    for i in range(2):
        panel = [z for z in group if z["id"][2][0] == str(i)]
        q = stats(panel)
        q["swap"] = shuffled(panel, "both")
        s["batch"].append(q)
    s["domain"] = {
        k: stats([z for z in group if z["id"][1] == k])
        for k in sorted(set(z["id"][1] for z in group))
    }
    challenge = {}
    for k in s["vs"]:
        scores = {t: d["vs"][k][0] - d["vs"][k][-1] for t, d in s["domain"].items()}
        top = sorted(scores, key=lambda x: -scores[x])[:2]
        challenge[k] = dict(
            removed=top,
            remain=sum(q for d, q in scores.items() if d not in top),
            spread=wl(score(0, x) for x in scores.values()),
        )
    s["delete"] = challenge
    s["examples"] = {
        k: [z["id"] for z in group if z[k]][:3]
        for k in ("realized", "spent", "collected", "joint_unique", "joint_hit")
    }
    return s


def review(folder, verify=False):
    log = read(folder / "models.json")[-1]
    data = [
        diagnostics(z, log["models"], log["selected"]) for z in load(folder, verify)
    ]
    result = {"selected": log["selected"], "promote": True}
    for mirror, name in enumerate(("native", "mirror")):
        result[name] = {}
        for i, a in enumerate(t.ARMS):
            g = [z for z in data if z["id"][-1] == i and int(z["id"][2][-1]) == mirror]
            s = section(g)
            result[name][a] = s
            if mirror:
                continue
            result["promote"] &= s["swap"]["both"]["passes"]
            for k in ("v49", "v50", "stump", "fixed"):
                result["promote"] &= s["delete"][k]["remain"] > 0
                result["promote"] &= all(
                    p["vs"][k][0] > p["vs"][k][-1] for p in s["batch"]
                )
    return result


if __name__ == "__main__":
    for name in sys.argv[1:] or ["timing51", "renew51"]:
        path = ROOT / name
        result = review(path, (path / "remote.json").exists())
        for a in t.ARMS:
            x = result["native"][a]
            print(
                name,
                a,
                x["vs"]["v49"],
                x["vs"]["v50"],
                x["swap"]["both"],
                x["counts"],
                flush=True,
            )
        print(result["promote"])
        put(path / "results.json", result)
