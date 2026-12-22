"""Independent, stdlib-only audit of the action space, deployment and paired scores."""

from .review42 import ROOT, load, net, count, fingerprint
from collections import Counter
from itertools import product
from hashlib import sha256
import json

Q = ROOT / "restore45"
SIZES = dict(
    bits=6,
    bbob=6,
    cuts=6,
    iris=4,
    regression=4,
    wmodel=6,
    star=6,
    bicluster=4,
    coverage=4,
    packing=4,
)
ALL = list(product(range(4), repeat=5))


def close(s):
    h = 0
    z = []
    for m in s:
        h |= m
        z.append(h)
    return tuple(z)


def mask(pred):
    return sum(1 << j for j, s in enumerate(ALL) if pred(s))


MONO = mask(lambda s: s == close(s))
FIXED = mask(lambda s: len(set(s)) == 1)
RANK = mask(lambda s: max(s) < 2)
PROP = mask(lambda s: all(m % 2 == 0 for m in s))
TIME = [mask(lambda s: s[t - 1] & ~s[t] == 0) for t in range(1, 5)]


def value(w, l, i):
    return ((w >> i) & 1) - ((l >> i) & 1)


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
    assert c["full"] == c["stage4"] and d["full"] == d["stage4"] == rel["old"] == 0
    assert d["old"] == rel["full"]
    assert ALL[c["closure"]] == close(ALL[c["full"]])
    assert (
        MONO >> c["no_restore"] & 1
        and RANK >> c["rank_only"] & 1
        and PROP >> c["proposal_only"] & 1
    )
    if min(x["r"]) >= 0:
        assert not any(c.values()) and x["calls"] == w == l == 0 and x["paths"] == 1
    else:
        assert 5 <= x["calls"] <= 1364 and x["paths"] <= 1024
        assert [
            c[k]
            for k in ("always_rank", "always_proposal", "always_both", "global_best")
        ] == [341, 682, 1023, 68]
    bycode = {0: 0}
    bynode = {0: (0, d["old"])}
    for k, i in c.items():
        assert 0 <= i < 1024 and rel[k] == value(w, l, i)
        j = nodes[k]
        assert 0 <= j < x["paths"] and bycode.setdefault(i, j) == j
        assert bynode.setdefault(j, (rel[k], d[k])) == (rel[k], d[k])
    for k in rel:
        assert d[k] in (-1, 0, 1) and rel[k] in (-1, 0, 1)
        assert (d["old"] - rel[k]) * d[k] >= 0


def unpack():
    for k, h in load(Q / "seal.json").items():
        assert sha256((ROOT / k).read_bytes().replace(b"\r\n", b"\n")).hexdigest() == h
    table = {}
    stamps = {}
    for t, size in SIZES.items():
        for b in (0, 1):
            sheet = load(Q / f"{t}{b}.json")
            assert set(sheet) == {
                f"{b}_{o}_{m}" for o in (0, 1) for m in range(1 + (t != "bbob"))
            }
            for k, rows in sheet.items():
                assert len(rows) == size * 4
                for i, x in enumerate(rows):
                    assert divmod(i, 4) == (x["i"], x["j"])
                    for a in ("main", "bare"):
                        check(x[a])
                table[t, k] = rows
                stamps[t, k] = fingerprint(rows)
    return table, stamps


def blocked(w, i):
    # First action after which no completion can still win. Zero if no win existed.
    if not w:
        return 0
    for t in range(1, 6):
        size = 4 ** (5 - t)
        if not (w >> (i // size * size)) & ((1 << size) - 1):
            return t
    return 6


def stats(rows):
    def victory(x):
        return x["delta"]["old"] > 0

    def wm(x):
        return int(x["win"], 16)

    def tally(data):
        return count(x["delta"]["old"] for x in data)

    def wins(data):
        return [len(data), sum(victory(x) for x in data)]

    can = [x for x in rows if wm(x)]
    need = [x for x in can if not wm(x) & MONO]
    restore = [x for x in rows if x["codes"]["closure"] != x["codes"]["full"]]
    change = [x for x in restore if x["leaf"]["closure"] != x["leaf"]["full"]]

    def blocked_at(x):
        return blocked(wm(x), x["codes"]["full"])

    return dict(
        n=len(rows),
        calls=len(rows) // 4 * 234,
        extra_tree=sum(x["calls"] for x in rows),
        paired={k: count(x["delta"][k] for x in rows) for k in rows[0]["delta"]},
        relative={
            k: count(x["relative"][k] for x in rows) for k in rows[0]["relative"]
        },
        eligible=sum(min(x["r"]) < 0 for x in rows),
        choices=len(set(x["codes"]["full"] for x in rows)),
        act=sum(x["codes"]["full"] != 0 for x in rows),
        moved=sum(x["leaf"]["full"] != 0 for x in rows),
        possible=wins(can),
        need_return=wins(need),
        fixed=sum(bool(wm(x) & FIXED) for x in can),
        rank_only=sum(bool(wm(x) & RANK) for x in can),
        proposal_only=sum(bool(wm(x) & PROP) for x in can),
        specific_time=[sum(not wm(x) & m for x in need) for m in TIME],
        blocked=[sum(blocked_at(x) == j for x in can) for j in range(1, 6)],
        blocked_need=[sum(blocked_at(x) == j for x in need) for j in range(1, 6)],
        restore=wins(restore),
        restore_moved=len(change),
        restore_gain=count(x["delta"]["closure"] for x in change),
        restore_dual=sum(victory(x) and x["delta"]["closure"] > 0 for x in change),
        no_restore_dual=sum(
            victory(x) and x["delta"]["no_restore"] > 0 for x in restore
        ),
        law={str(j): tally(x for x in rows if x["law"] == j) for j in range(4)},
        unguided=sum(x["codes"]["full"] == x["codes"]["without_model"] for x in rows),
        stale_twin=sum(x["codes"]["full"] == x["codes"]["stale"] for x in rows),
        stale_path=sum(x["leaf"]["full"] == x["leaf"]["stale"] for x in rows),
        stale_dual=sum(victory(x) and x["delta"]["stale"] > 0 for x in rows),
    )


def evaluate(table, m, arm):
    rows = [(t, k, x[arm]) for (t, k), a in table.items() if k.endswith(m) for x in a]
    req = ["old", "single", "no_restore"]
    if m == "0" and arm == "main":
        req += ["v44b", "global_best", "stale"]
    batches = [stats([x for t, k, x in rows if k.startswith(str(b))]) for b in range(2)]
    return dict(
        total=stats([x for t, k, x in rows]),
        batches=batches,
        domains={
            u: stats([x for t, k, x in rows if t == u])
            for u in SIZES
            if m == "0" or u != "bbob"
        },
        passed=all(net(b["paired"][s]) > 0 for b in batches for s in req),
    )


def summarize(table):
    result = {
        mode: {a: evaluate(table, str(i), a) for a in ("main", "bare")}
        for i, mode in enumerate(("native", "mirror"))
    }
    result["passed"] = all(z["passed"] for r in result.values() for z in r.values())
    return result


def run():
    table, stamps = unpack()
    remote = load(Q / "remote.json")
    pairs = [(t, k, d) for group in remote.values() for t, k, d in group]
    assert (
        len(remote) == 20
        and len(pairs) == len(stamps) == 76
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    return summarize(table)


if __name__ == "__main__":
    r = run()
    p = ROOT / "review45.json"
    if not p.exists():
        p.write_bytes((json.dumps(r, indent=1, sort_keys=True) + "\n").encode())
    assert r == load(p)
    print("REVIEW45", r["passed"], r["native"]["main"]["total"]["paired"]["old"])
