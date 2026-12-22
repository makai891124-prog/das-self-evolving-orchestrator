"""Read finite outcome tables without loading controllers, numerical libraries or tasks."""

from .review45 import ROOT, load, net, count, fingerprint, sha256, ALL, value, blocked
from collections import Counter, defaultdict
import json

Q = ROOT / "merge46"
TAGS = "bits bbob cuts iris regression wmodel star bicluster coverage packing communities".split()
ARMS = ("main", "cut", "bare")
PRIMARY = ("old", "one", "two", "three", "v45b", "single", "uniform")


def check(x):
    p = x["prefix"]
    n = x["n"]
    assert 0 < p <= 36 and n == p + (54 - p) // 2 and len(x["r"]) == 49 - n
    assert x["law"] in range(4)
    w, l = [int(x[k], 16) for k in ("win", "loss")]
    assert not w & l and not (w | l) & 1 and 0 <= (w | l) < 1 << 1024
    d = x["delta"]
    rel = x["relative"]
    c = x["codes"]
    nodes = x["leaf"]
    assert d.keys() == rel.keys() and c.keys() == nodes.keys()
    assert d["shared"] == rel["old"] == 0 and d["old"] == rel["shared"]
    assert c["pool4"] == c["shared"] and c["stage9"] == c["full"]
    assert (
        c["first"] + c["late"] == c["shared"]
        and c["first"] % 256 == 0
        and c["late"] < 256
    )
    if min(x["r"]) >= 0:
        assert (
            not any(c.values())
            and x["calls"] == w == l == 0
            and x["paths"] == 1
            and not x["root"]
        )
    else:
        assert 5 <= x["calls"] <= 1364 and x["paths"] <= 1024 and len(x["root"]) == 93
        assert x["root"][:3] == [x["law"], len(x["r"]), min(x["r"])]
        assert [c[k] for k in ("one", "two", "three", "uniform")] == [256, 512, 768, 68]
    bycode = {0: 0}
    bynode = {0: (0, d["old"])}
    for k, i in c.items():
        assert 0 <= i < 1024 and rel[k] == value(w, l, i)
        j = nodes[k]
        assert 0 <= j < x["paths"] and bycode.setdefault(i, j) == j
        assert bynode.setdefault(j, (rel[k], d[k])) == (rel[k], d[k])
    for k in rel:
        assert (
            d[k] in (-1, 0, 1)
            and rel[k] in (-1, 0, 1)
            and (d["old"] - rel[k]) * d[k] >= 0
        )


def unpack():
    for k, h in load(Q / "seal.json").items():
        assert sha256((ROOT / k).read_bytes().replace(b"\r\n", b"\n")).hexdigest() == h
    table = {}
    stamps = {}
    for t in TAGS:
        for b in (0, 1):
            sheet = load(Q / f"{t}{b}.json")
            assert set(sheet) == {
                f"{b}_{o}_{m}" for o in (0, 1) for m in range(1 + (t != "bbob"))
            }
            for k, rows in sheet.items():
                assert len(rows) == 16
                for i, x in enumerate(rows):
                    assert divmod(i, 4) == (x["i"], x["j"])
                    assert x["cut"]["prefix"] == x["bare"]["prefix"]
                    for a in ARMS:
                        check(x[a])
                table[t, k] = rows
                stamps[t, k] = fingerprint(rows)
    return table, stamps


def bound(w, l, c, h):
    length = 4 ** (5 - h)
    start = c // length * length
    valid = (1 << length) - 1
    if (w >> start) & valid:
        return 1
    return -int((l >> start) & valid == valid)


def profile(rows):
    items = [(int(x["win"], 16), int(x["loss"], 16), x) for x in rows]

    def value_at(k, h):
        return count(
            bound(w, l, 0 if k == "old" else x["codes"][k], h) for w, l, x in items
        )

    keys = rows[0]["codes"]
    trace = [value_at("shared", i) for i in range(6)]
    assert all(q[0] >= z[0] and q[1] <= z[1] for q, z in zip(trace, trace[1:]))
    assert trace[-1] == count(x["delta"]["old"] for x in rows)
    starts = {
        k: value_at(k, 1)
        for k in (
            "old",
            "one",
            "two",
            "three",
            "shared",
            "v45b",
            "full",
            "reach",
            "ceiling",
            "without_model",
        )
    }
    matrix = Counter(
        (bound(w, l, 0, 1), bound(w, l, x["codes"]["shared"], 1)) for w, l, x in items
    )

    def seq(k):
        return count(x["delta"][k] for x in rows)

    return dict(
        n=len(rows),
        budget=len(rows) // 4 * 234,
        extra=sum(x["calls"] for x in rows),
        eligible=sum(bool(x["root"]) for x in rows),
        trace=trace,
        first=starts,
        fixed_margin=net(starts["shared"])
        - max(net(starts[k]) for k in ("old", "one", "two", "three")),
        matrix={f"{a},{b}": n for (a, b), n in matrix.items()},
        new_wins=sum(
            bound(w, l, 0, 1) < 1 and x["delta"]["old"] > 0 for w, l, x in items
        ),
        schedules=len(set(x["codes"]["shared"] for x in rows)),
        paid_changed=sum(bool(x["leaf"]["shared"]) for x in rows),
        removed={
            k: sum(x["leaf"][k] != x["leaf"]["shared"] for x in rows) for k in keys
        },
        relative={
            k: count(x["relative"][k] for x in rows) for k in rows[0]["relative"]
        },
        paired={k: seq(k) for k in rows[0]["delta"]},
    )


def evaluate(table, mode, arm):
    rows = [
        (tag, k, x[arm])
        for (tag, k), group in table.items()
        if k[-1] == mode
        for x in group
    ]
    batches = [profile([r for t, k, r in rows if k[0] == b]) for b in "01"]
    domains = {
        tag: profile([r for t, k, r in rows if t == tag])
        for tag in TAGS
        if tag != "bbob" or mode == "0"
    }
    passed = all(net(q["paired"][key]) > 0 for q in batches for key in PRIMARY)
    if mode == "0" and arm == "main":
        passed = passed and all(
            q["fixed_margin"] > 0 and net(q["paired"]["without_model"]) > 0
            for q in batches
        )
    return dict(
        total=profile([r for t, k, r in rows]),
        batches=batches,
        designs={
            f"{b}_{o}": profile([r for t, k, r in rows if k[0] == b and k[2] == o])
            for b in "01"
            for o in "01"
        },
        domains=domains,
        passed=passed,
    )


def summarize(table):
    result = {
        mode: {arm: evaluate(table, str(i), arm) for arm in ARMS}
        for i, mode in enumerate(("native", "mirror"))
    }
    result["passed"] = all(x["passed"] for z in result.values() for x in z.values())
    result["withdrawal"] = {
        mode: {
            key: count(
                r[key]
                for (t, k), rows in table.items()
                if k[-1] == str(i)
                for r in rows
            )
            for key in ("front", "router")
        }
        for i, mode in enumerate(("native", "mirror"))
    }
    # Main and cut prefixes are purchased separately. Cut and bare share a prefix.
    rows = [x for group in table.values() for x in group]
    costs = dict(
        priors=len(rows) // 4 * 18,
        prefixes=sum(x[arm]["prefix"] for x in rows for arm in ("main", "cut")),
        tails=sum(54 - x[arm]["prefix"] for x in rows for arm in ARMS),
        trees=sum(x[arm]["calls"] for x in rows for arm in ARMS),
    )
    costs["references"] = 8 * costs["tails"]
    result["account"] = dict(**costs, total=sum(costs.values()))
    return result


def run():
    table, stamps = unpack()
    remote = load(Q / "remote.json")
    pairs = [(t, k, d) for group in remote.values() for t, k, d in group]
    assert (
        len(remote) == 22
        and len(pairs) == len(stamps) == 84
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    return summarize(table)


if __name__ == "__main__":
    summary = run()
    p = ROOT / "review46.json"
    if not p.exists():
        p.write_bytes((json.dumps(summary, sort_keys=True, indent=1) + "\n").encode())
    assert load(p) == summary
    print(
        "REPORT46",
        summary["passed"],
        summary["native"]["main"]["total"]["paired"]["old"],
    )
