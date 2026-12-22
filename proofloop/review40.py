"""v40 grading. Align receipts by instance and verify independent fingerprints before reporting."""

from .review39 import ROOT, load, count
from collections import Counter, defaultdict
from hashlib import sha256
import json

HERE = ROOT / "moves40"
SIZES = dict(bits=25, bbob=24, cuts=8, digits=10, iris=10)


def checkrow(row, n):
    y = row["delta"]
    assert 0 <= row["pick"] < n and y["c" + str(row["pick"])] == 0
    assert row["stages"][-1] == y["local"]
    assert row["oracle"] >= y["local"] and row["strong"] >= y["retry"]
    paid = row["cost"]
    assert row["prefix"] + paid["calls"] == 54
    assert 0 <= paid.get("fallback", 0) <= paid["calls"]
    assert (
        0 <= paid["win_new"] <= paid["novel"] <= paid["calls"] - paid.get("fallback", 0)
    )
    assert paid["direct"] >= paid["win_new"]
    x = row["next"]
    if x:
        assert x["before"] + x["added"] == x["after"] + x["removed"]
        assert x["shadow"] >= max(x["shell"], x["before"], x["after"])
        assert x["joint"] == int(x["win"] == x["gain"] == x["rank"] == 1)
        assert x["wide"] == int(x["joint"] and x["local"] == 1)
        assert x["damage"] == int(x["win"] == 1 and x["gain"] == x["rank"] == -1)


def total(items):
    cost = Counter()
    opportunities = []
    menu = Counter()
    for r in items:
        cost.update(r["cost"])
        cost["prefix"] += r["prefix"]
        if r["next"]:
            v = r["next"]
            opportunities.append(v)
            menu.update(
                {
                    k: c
                    for k, c in v.items()
                    if k not in ("gain", "rank", "scores", "at", "local")
                }
            )
            menu["broke_and_joint"] += v["breaks"] * v["joint"]
            menu["broke_and_wide"] += v["breaks"] * v["wide"]
    assert cost["prefix"] + cost["calls"] == 54 * len(items)
    return dict(
        n=len(items),
        calls=len(items) // 4 * 234,
        cost=cost,
        menu=menu,
        comparable=len(opportunities),
        next={k: count(x[k] for x in opportunities) for k in ("gain", "rank", "local")},
        stages=[count(r["stages"][j] for r in items) for j in range(4)],
        picks=Counter(str(r["pick"]) for r in items),
        pairs={k: count(r["delta"][k] for r in items) for k in items[0]["delta"]},
        upper={k: count(r[k] for r in items) for k in ("oracle", "strong", "without")},
    )


def sign(z):
    return int(z > 0) - int(z < 0)


def net(z):
    return z[0] - z[1]


def review40(verify=True):
    plan = load(HERE / "selection.json")
    n = len(plan["order"])
    remote = {}
    if verify:
        for job in load(HERE / "remote.json").values():
            for t, k, h in job:
                assert (t, k) not in remote
                remote[t, k] = h
        assert len(remote) == 36
    halves = {}
    cases = {}
    distinct = set()
    for flip in (0, 1):
        groups = defaultdict(list)
        domains = defaultdict(list)
        types = defaultdict(list)
        for t, size in SIZES.items():
            if t == "bbob" and flip:
                continue
            for b in (0, 1):
                data = load(HERE / f"{t}{b}.json")
                assert set(data) == {
                    f"{b}_{off}_{side}"
                    for off in range(2)
                    for side in range(1 if t == "bbob" else 2)
                }
                for off in (0, 1):
                    key = f"{b}_{off}_{flip}"
                    items = data[key]
                    if verify:
                        assert (
                            remote.pop((t, key))
                            == sha256(
                                json.dumps(
                                    items, sort_keys=True, separators=(",", ":")
                                ).encode()
                            ).hexdigest()
                        )
                    assert [(r["i"], r["j"]) for r in items] == [
                        (i, j) for i in range(size) for j in range(4)
                    ]
                    groups[key].extend(items)
                    domains[t].extend(items)
                    for r in items:
                        checkrow(r, n)
                        types[t, r["i"]].append(r)
                        obs = r["next"]
                        if obs.get("joint"):
                            distinct.add((t, b, r["i"], r["j"]))
                        for flag in ("joint", "damage", "wide"):
                            if obs.get(flag):
                                cases.setdefault(
                                    f"{t}_{flip}_{flag}",
                                    dict(key=key, i=r["i"], j=r["j"], **obs),
                                )
        assert all(len(v) == 16 for v in types.values())
        overall = total([v for block in groups.values() for v in block])
        per_type = {
            m: count(
                sign(sum(r["delta"][m] for r in block)) for block in types.values()
            )
            for m in overall["pairs"]
        }
        ceilings = {
            m: count(sign(sum(r[m] for r in block)) for block in types.values())
            for m in overall["upper"]
        }
        halves["mirror" if flip else "native"] = dict(
            overall=overall,
            types=per_type,
            ceilings=ceilings,
            panels={k: total(x) for k, x in groups.items()},
            domains={k: total(x) for k, x in domains.items()},
        )
    assert not remote
    a = halves["native"]
    b = halves["mirror"]["overall"]
    tests = {
        k: all(net(p["pairs"][k]) > 0 for p in a["panels"].values())
        for k in ("local", "retry", "v39", "v37", "original", "uniform", "frozen")
    }
    tests["no_domain_loss"] = all(
        net(p["pairs"]["local"]) >= 0 for p in a["domains"].values()
    )
    tests["mirror"] = all(net(b["pairs"][k]) > 0 for k in ("local", "retry"))
    tests["without37"] = net(a["overall"]["upper"]["without"]) > 0
    tests["no_errors"] = not (a["overall"]["cost"]["error"] or b["cost"]["error"])
    routing = {
        k: net(a["overall"]["pairs"][k])
        for k in ["mute"] + ["c" + str(j) for j in range(n)]
    }
    return dict(
        **halves,
        tests=tests,
        solver_pass=all(tests.values()),
        route_net=routing,
        route_pass=min(routing.values()) > 0,
        examples=cases,
        distinct_joint=len(distinct),
    )


if __name__ == "__main__":
    d = review40()
    p = ROOT / "review40.json"
    if not p.exists():
        p.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert load(p) == d
    print(d["tests"], d["route_net"])
