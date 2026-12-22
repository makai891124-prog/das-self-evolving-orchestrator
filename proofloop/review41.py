"""Audit sealed decisions independently of the ML stack."""

from .review40 import count, net, load, sign, ROOT
from collections import Counter, defaultdict
import json
from hashlib import sha256

LAB = ROOT / "scope41"
COUNTS = dict(bits=25, bbob=24, cuts=8, digits=10, iris=10, independent=8)


def check41(r):
    assert r["calls"] == len(r["moves"]) == 54 - r["prefix"]
    assert set(r["moves"]) <= set(range(7)) and 0 <= r["fallback"] <= r["calls"]
    assert r["switches"] == sum(x != y for x, y in zip(r["moves"], r["moves"][1:]))
    assert r["changed"] == sum(x != r["orient"] for x in r["moves"])
    assert 0 <= r["hit"] <= r["wins"] <= r["calls"] - r["fallback"]
    assert r["stages"][-1] == r["delta"]["simple"]
    assert r["recover"] == r["delta"]["local"]
    assert r["upper"] >= max(r["local40"], r["commit"])
    assert r["delta"]["best"] <= min(r["delta"][k] for k in ["v40", "simple", "commit"])
    if r["moves"][0] == r["orient"]:
        assert r["delta"]["commit"] == r["delta"]["simple"]
    if not r["switches"]:
        assert r["delta"]["commit"] == 0


def stats41(rows):
    price = Counter()
    moves = Counter()
    for r in rows:
        price.update(
            {
                k: r[k]
                for k in (
                    "prefix",
                    "calls",
                    "fallback",
                    "changed",
                    "switches",
                    "wins",
                    "hit",
                )
            }
        )
        moves.update(str(x) for x in r["moves"])
        price["dynamic"] += int(bool(r["switches"]))
    return dict(
        n=len(rows),
        calls=len(rows) * 234 // 4,
        price=price,
        usage=moves,
        paired={m: count(x["delta"][m] for x in rows) for m in rows[0]["delta"]},
        stages=[count(x["stages"][t] for x in rows) for t in range(4)],
        withdraw=count(x["withdraw"] for x in rows),
        v40_local=count(x["local40"] for x in rows),
        ceiling=count(x["upper"] for x in rows),
        failures={
            key: {
                field: count(
                    x[field] for x in rows if x["local40"] < 0 and x["upper"] == level
                )
                for field in ("commit", "recover")
            }
            for level, key in [(1, "beat"), (0, "tie"), (-1, "lose")]
        },
    )


def historical():
    labels = load(LAB / "losses.json")
    rows = load(LAB / "resolution.json")
    stats = Counter()
    paired = []
    for loss, r in zip(labels, rows, strict=True):
        assert loss["idx"] == r["idx"] and r["group"] == loss["upper"]
        assert loss["old"] < 0 and loss["upper"] == max(loss["result"])
        key = {1: "beat", 0: "tie", -1: "lose"}[loss["upper"]]
        y = loss["result"]
        stats[key] += 1
        stats[key + "_simple_wins"] += int(y[loss["simple"]] == 1)
        stats[key + "_same_word_wins"] += int(
            any(t[loss["pick"]] == 1 for t in loss["tapes"])
        )
        stats[key + "_other_tape_wins"] += int(any(1 in t for t in loss["tapes"]))
        collision = False
        for j, (p, t) in enumerate(zip(r["probes"], [y] + loss["tapes"], strict=True)):
            assert t[p["first"]] == p["immediate"]
            if 1 in t and 1 in y and not any(a == b == 1 for a, b in zip(y, t)):
                collision = True
                paired.append(
                    dict(
                        idx=r["idx"],
                        tape=j,
                        first=y,
                        alternate=t,
                        route=[r["probes"][0], p],
                    )
                )
        stats[key + "_conflict"] += int(collision)
    assert stats == load(LAB / "diagnosis.json")["stats"]
    return dict(
        first=stats,
        conflicts=paired,
        second={
            label: {
                k: count(r["probes"][0][k] for r in rows if r["group"] == n)
                for k in ("choice", "immediate")
            }
            for n, label in [(1, "beat"), (0, "tie"), (-1, "lose")]
        },
    )


def review41(verify=True):
    proofs = {}
    if verify:
        for entries in load(LAB / "remote.json").values():
            for t, k, h in entries:
                assert (t, k) not in proofs
                proofs[t, k] = h
        assert len(proofs) == 44
    result = {}
    examples = {}
    for side, name in enumerate(["native", "mirror"]):
        sets = defaultdict(list)
        domains = defaultdict(list)
        types = defaultdict(list)
        for t, size in COUNTS.items():
            if side and t == "bbob":
                continue
            for b in (0, 1):
                data = load(LAB / f"{t}{b}.json")
                assert set(data) == {
                    f"{b}_{o}_{m}"
                    for o in (0, 1)
                    for m in range(1 if t == "bbob" else 2)
                }
                for off in (0, 1):
                    k = f"{b}_{off}_{side}"
                    rows = data[k]
                    if verify:
                        assert (
                            proofs.pop((t, k))
                            == sha256(
                                json.dumps(
                                    rows, sort_keys=True, separators=(",", ":")
                                ).encode()
                            ).hexdigest()
                        )
                    assert [(r["i"], r["j"]) for r in rows] == [
                        (i, j) for i in range(size) for j in range(4)
                    ]
                    sets[k].extend(rows)
                    domains[t].extend(rows)
                    for r in rows:
                        check41(r)
                        types[t, r["i"]].append(r)
                        for typ, valid in [
                            (
                                "extension",
                                r["delta"]["best"] == 1
                                and r["upper"] == -1
                                and r["recover"] == 1,
                            ),
                            (
                                "overruled",
                                r["delta"]["simple"] == -1
                                and r["delta"]["commit"] == -1,
                            ),
                            ("miss", r["recover"] == -1 and r["upper"] == 1),
                        ]:
                            if valid:
                                examples.setdefault(
                                    typ + "_" + t + "_" + name, [t, k, r["i"], r["j"]]
                                )
        overall = stats41([r for p in sets.values() for r in p])
        assert all(len(v) == 16 for v in types.values())
        result[name] = dict(
            all=overall,
            domains={t: stats41(v) for t, v in domains.items()},
            blocks={k: stats41(v) for k, v in sets.items()},
            families={
                m: count(
                    sign(sum(x["delta"][m] for x in rows)) for rows in types.values()
                )
                for m in overall["paired"]
            },
        )
    assert not proofs
    a = result["native"]
    m = result["mirror"]["all"]
    tests = {
        k: all(net(b["paired"][k]) > 0 for b in a["blocks"].values())
        for k in ["simple", "local", "retry", "v40", "original", "first", "mask"]
    }
    tests["domains"] = all(
        net(d["paired"]["simple"]) >= 0 for d in a["domains"].values()
    )
    tests["mirror"] = all(net(m["paired"][k]) > 0 for k in ["simple", "retry"])
    tests["bare"] = net(a["all"]["withdraw"]) > 0
    evidence = {
        k: all(net(z["paired"][k]) > 0 for z in (a["all"], m))
        for k in ["commit", "static", "shuffle", "attack"]
    }
    return dict(
        **result,
        tests=tests,
        evidence=evidence,
        solver_pass=all(tests.values()),
        evidence_pass=all(evidence.values()),
        replay=historical(),
        examples=examples,
    )


if __name__ == "__main__":
    d = review41()
    p = ROOT / "review41.json"
    if not p.exists():
        p.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert d == load(p)
    print(d["tests"], d["evidence"])
