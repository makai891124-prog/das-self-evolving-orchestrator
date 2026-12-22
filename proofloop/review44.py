"""Check v44 using signed comparisons, elapsed costs, disjoint controller states and remote digests."""

from .review42 import count, net, fingerprint, load, ROOT
from collections import Counter
from hashlib import sha256
import json

HERE = ROOT / "recall44"
SIZES = dict(
    bits=8,
    bbob=8,
    cuts=6,
    iris=4,
    independent=4,
    matching=4,
    regression=4,
    wmodel=6,
    star=6,
    bicluster=6,
)
NEW = ["wmodel", "star", "bicluster"]


def check(r):
    assert 1 <= r["prefix"] <= 36
    n = r["n"]
    assert n == r["prefix"] + (54 - r["prefix"]) // 2
    trace = r["trace"]
    d = r["delta"]
    rel = r["relative"]
    assert trace["self"] == trace["stage4"] and d["stage4"] == 0
    assert rel["old"] == 0 and d["old"] == rel["stage4"]
    assert set(rel) == set(d) and r["old_single"] == -rel["single"]
    assert rel["visible"] >= -1
    for name, (c, a) in trace.items():
        assert 0 <= a < 8 and n <= c <= 54 and (a == 0) == (c == 54)
        if name == "plain":
            assert a < 6
        if name == "now":
            assert c == n
        if name != "self" and a < 2:
            assert rel[name] == 0
        if name != "self" and trace["self"] == [c, a]:
            assert d[name] == 0
    c, a = trace["self"]
    if a < 2:
        assert not r["changed"]
    if not r["changed"]:
        assert d["old"] == 0
    assert 0 <= r["hidden"] <= c - n and 0 <= r["physical"] <= 54 - c
    if a < 6:
        assert r["hidden"] == 0
    if not r["hidden"]:
        assert not r["physical"] and not r["lost_best"]
    if not r["physical"]:
        assert d["visible"] == 0
    if c == n:
        assert d["earlier"] == 0
    if c == 53 and a >= 2:
        assert d["later"] == d["old"]
    for k in d:
        assert d[k] in (-1, 0, 1) and rel[k] in (-1, 0, 1)
        if d["old"] != rel[k] and (d["old"] * rel[k] != 0):
            assert d[k] == d["old"]
    test = r["test"]
    assert (test is not None) == bool(r["hidden"] and c < 53)
    if test:
        assert all(len(t) == 4 for t in test.values())
        assert all(k in (0, 1) for c in ("open", "undo") for k in test[c])
        assert set(test["paired"]) <= {0, 1, -1}
        assert test["paired"][[3, 0][a - 6]] == d["visible"]
    return True


def extract():
    for k, sha in load(HERE / "seal.json").items():
        assert (
            sha256((ROOT / k).read_bytes().replace(b"\r\n", b"\n")).hexdigest() == sha
        )
    data = {}
    stamps = {}
    for t, size in SIZES.items():
        for b in (0, 1):
            doc = load(HERE / f"{t}{b}.json")
            assert set(doc) == {
                f"{b}_{o}_{m}" for o in (0, 1) for m in range(1 + (t != "bbob"))
            }
            for k, rows in doc.items():
                assert len(rows) == 4 * size
                for i, r in enumerate(rows):
                    assert divmod(i, 4) == (r["i"], r["j"])
                    for arm in ("main", "bare"):
                        check(r[arm])
                stamps[t, k] = fingerprint(rows)
                data[t, k] = rows
    assert len(stamps) == 76
    return data, stamps


def dominates(test):
    u = {j for j, z in enumerate(test["undo"]) if z}
    x = {j for j, z in enumerate(test["open"]) if z}
    d = test["paired"]
    return int(u > x and min(d) >= 0 and max(d) > 0) - int(
        u < x and max(d) <= 0 and min(d) < 0
    )


def summary(rows):
    def pair(xs, key="old"):
        return count(r["delta"][key] for r in xs)

    reviewed = [r for r in rows if r["trace"]["self"][1] >= 2]
    readout = [r for r in reviewed if r["trace"]["self"][1] >= 6]
    hidden = [r for r in rows if r["hidden"]]
    moved = [r for r in hidden if r["physical"]]
    tests = [r["test"] for r in hidden if r["test"]]
    stop = [r for r in rows if r["trace"]["self"][1] == 1]
    return dict(
        n=len(rows),
        budget=len(rows) // 4 * 234,
        paired={k: pair(rows, k) for k in rows[0]["delta"]},
        relative={
            k: count(r["relative"][k] for r in rows) for k in rows[0]["relative"]
        },
        choose=len(reviewed),
        late=sum(r["trace"]["self"][0] > r["n"] for r in reviewed),
        locked=len(stop),
        unchanged=sum(not r["changed"] for r in reviewed),
        executed=sum(r["changed"] for r in rows),
        times=dict(Counter(str(r["trace"]["self"][0]) for r in reviewed)),
        bytime={
            str(t): pair([r for r in reviewed if r["trace"]["self"][0] == t])
            for t in sorted(set(r["trace"]["self"][0] for r in reviewed))
        },
        timing={
            k: pair(reviewed, k)
            for k in ("earlier", "later", "stale", "random", "now", "clock")
        },
        sensitive={
            k: sum(r["trace"]["self"] != r["trace"][k] for r in rows)
            for k in ("stale", "flipped", "attack", "clock", "plain")
        },
        projected=len(readout),
        hidden=len(hidden),
        physical=len(moved),
        best_hidden=sum(r["lost_best"] for r in hidden),
        hidden_vs_old=pair(hidden),
        physical_vs_old=pair(moved),
        physical_vs_visible=pair(moved, "visible"),
        withheld=sum(r["hidden"] for r in hidden),
        differing_locations=sum(r["physical"] for r in hidden),
        strict=count(dominates(t) for t in tests),
        tails=count(z for t in tests for z in t["paired"]),
        bigger=count(
            int(sum(t["undo"]) > sum(t["open"])) - int(sum(t["undo"]) < sum(t["open"]))
            for t in tests
        ),
        mixed=sum(min(t["paired"]) < 0 < max(t["paired"]) for t in tests),
        undo_rescues=sum(
            r["relative"]["visible"] < 0 and r["delta"]["old"] >= 0 for r in moved
        ),
        undo_harms=sum(
            r["relative"]["visible"] >= 0 and r["delta"]["old"] < 0 for r in moved
        ),
        crossover=dict(
            Counter(
                str(r["relative"]["visible"]) + "/" + str(r["delta"]["old"])
                for r in moved
            )
        ),
        avoided=sum(r["old_single"] < 0 and r["delta"]["single"] >= 0 for r in rows),
        lost=sum(r["old_single"] >= 0 and r["delta"]["single"] < 0 for r in rows),
    )


def assess(data, mode, arm):
    z = [(t, k, r) for (t, k), group in data.items() if k.endswith(mode) for r in group]
    a = summary([r[arm] for t, k, r in z])
    by = {
        t: summary([r[arm] for u, k, r in z if u == t])
        for t in sorted(set(t for t, k, r in z))
    }
    blocks = {
        k: summary([r[arm] for t, h, r in z if h == k])
        for k in sorted(set(k for t, k, r in z))
    }
    new = summary([r[arm] for t, k, r in z if t in NEW])

    def wins(fields):
        return all(net(b["paired"][f]) > 0 for f in fields for b in blocks.values())

    steady = wins(["old", "single", "local", "restart"]) and all(
        net(b["paired"]["old"]) > 0 for b in list(by.values()) + [new]
    )
    informed = wins(["stale", "random", "now", "clock"])
    expands = wins(["plain", "visible"]) and all(
        net(b["strict"]) > 0 for b in blocks.values()
    )
    cases = {}
    for t, k, row in z:
        r = row[arm]
        d = r["delta"]
        test = r["test"]
        for tag, b in dict(
            rescue=d["visible"] > 0 and d["old"] > 0,
            injury=d["visible"] < 0 and d["old"] < 0,
            dominates=test and dominates(test) == 1,
            damages=test and dominates(test) == -1,
            exact=d["earlier"] > 0 and d["later"] > 0 and d["old"] > 0,
            hidden_inert=r["hidden"] and not r["physical"],
            evidence=d["stale"] > 0 and d["old"] > 0,
            misled=d["stale"] < 0 and d["old"] < 0,
        ).items():
            if b and tag not in cases:
                cases[tag] = [t, k, row["i"], row["j"]]
    return dict(
        total=a,
        domains=by,
        blocks=blocks,
        new=new,
        examples=cases,
        steady=steady,
        informed=informed,
        expands=expands,
    )


def review():
    data, stamps = extract()
    remote = load(HERE / "remote.json")
    pairs = [(t, k, d) for v in remote.values() for t, k, d in v]
    assert (
        len(remote) == 20
        and len(pairs) == 76
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    out = {}
    for mode in "01":
        a = {arm: assess(data, mode, arm) for arm in ("main", "bare")}
        a["prefix"] = count(
            r["prefix_change"]
            for (t, k), group in data.items()
            if k.endswith(mode)
            for r in group
        )
        out[("native", "mirror")[int(mode)]] = a
    out["pass"] = {
        test: all(a[arm][test] for a in out.values() for arm in ("main", "bare"))
        for test in ("steady", "informed", "expands")
    }
    return out


if __name__ == "__main__":
    r = review()
    p = ROOT / "review44.json"
    if not p.exists():
        p.write_bytes((json.dumps(r, indent=1, sort_keys=True) + "\n").encode())
    assert r == load(p)
    print("PAIRED44", r["pass"])
