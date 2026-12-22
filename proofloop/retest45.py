"""Independent checks for the follow-up. Does a single interval ever suffice?"""

from .review45 import (
    ROOT,
    load,
    net,
    count,
    fingerprint,
    sha256,
    SIZES,
    MONO,
    ALL,
    close,
    mask,
    value,
    blocked,
    Counter,
    json,
)

Q = ROOT / "duration45"


def interval(s):
    z = [i for i, m in enumerate(s) if m]
    return bool(z) and z[-1] - z[0] + 1 == len(z) and len(set(s[i] for i in z)) == 1


INTERVAL = mask(interval)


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
    assert d["joint"] == rel["old"] == 0 and d["old"] == rel["joint"]
    assert not x["interval"] or w & INTERVAL
    assert not d["old"] > 0 or x["interval"]
    for k in ("joint", "rare", "full", "seek"):
        assert ALL[c[k + "_hold"]] == close(ALL[c[k]])
    if min(x["r"]) >= 0:
        assert not any(c.values()) and x["calls"] == w == l == 0 and x["paths"] == 1
    else:
        assert 5 <= x["calls"] <= 1364 and x["paths"] <= 1024
        assert c["fixed_anchor"] == 512 and c["global_best"] == 68
    bycode = {0: 0}
    bynode = {0: (0, d["old"])}
    for k, i in c.items():
        assert 0 <= i < 1024 and rel[k] == value(w, l, i)
        if k not in ("prior", "global_best") and i:
            assert INTERVAL >> i & 1
        j = nodes[k]
        assert 0 <= j < x["paths"] and bycode.setdefault(i, j) == j
        assert bynode.setdefault(j, (rel[k], d[k])) == (rel[k], d[k])
    for k in rel:
        assert (
            d[k] in (-1, 0, 1)
            and rel[k] in (-1, 0, 1)
            and (d["old"] - rel[k]) * d[k] >= 0
        )
    if w and not w & MONO and d["old"] == 1:
        assert d["joint_hold"] == 1


def unpack():
    for k, h in load(Q / "seal.json").items():
        assert sha256((ROOT / k).read_bytes().replace(b"\r\n", b"\n")).hexdigest() == h
    table = {}
    stamps = {}
    for t in SIZES:
        for b in (0, 1):
            sheet = load(Q / f"{t}{b}.json")
            assert set(sheet) == {
                f"{b}_{o}_{m}" for o in (0, 1) for m in range(1 + (t != "bbob"))
            }
            for k, rows in sheet.items():
                assert len(rows) == 12
                for i, x in enumerate(rows):
                    assert divmod(i, 4) == (x["i"], x["j"])
                    assert x["cut"]["prefix"] == x["bare"]["prefix"]
                    for a in ("main", "bare", "cut"):
                        check(x[a])
                table[t, k] = rows
                stamps[t, k] = fingerprint(rows)
    return table, stamps


def stats(rows):
    def win(x):
        return x["delta"]["old"] > 0

    def wm(x):
        return int(x["win"], 16)

    def pair(data):
        return [len(data), sum(win(x) for x in data)]

    can = [x for x in rows if wm(x)]
    need = [x for x in can if not wm(x) & MONO]
    restore = [x for x in rows if x["codes"]["joint_hold"] != x["codes"]["joint"]]
    return dict(
        n=len(rows),
        calls=len(rows) // 4 * 234,
        extra_tree=sum(x["calls"] for x in rows),
        paired={k: count(x["delta"][k] for x in rows) for k in rows[0]["delta"]},
        relative={
            k: count(x["relative"][k] for x in rows) for k in rows[0]["relative"]
        },
        eligible=sum(min(x["r"]) < 0 for x in rows),
        choices=len(set(x["codes"]["joint"] for x in rows)),
        act=sum(x["codes"]["joint"] != 0 for x in rows),
        moved=sum(x["leaf"]["joint"] != 0 for x in rows),
        possible=pair(can),
        need_return=pair(need),
        interval=sum(x["interval"] for x in can),
        restricted=sum(x["interval"] for x in need),
        captured={k: sum(x["relative"][k] > 0 for x in need) for k in rows[0]["codes"]},
        blocked=[
            sum(blocked(wm(x), x["codes"]["joint"]) == j for x in need)
            for j in range(1, 6)
        ],
        restored=pair(restore),
        restore_moved=sum(
            x["leaf"]["joint_hold"] != x["leaf"]["joint"] for x in restore
        ),
        restore_dual=sum(win(x) and x["delta"]["joint_hold"] > 0 for x in restore),
        actions=dict(
            Counter("".join(map(str, ALL[x["codes"]["joint"]])) for x in rows)
        ),
    )


def evaluate(table, m, arm):
    rows = [(t, k, x[arm]) for (t, k), a in table.items() if k.endswith(m) for x in a]
    req = ["old", "single", "prior", "joint_hold", "global_best"]
    batches = [stats([x for t, k, x in rows if k.startswith(str(b))]) for b in range(2)]
    return dict(
        total=stats([x for t, k, x in rows]),
        batches=batches,
        domains={
            u: stats([x for t, k, x in rows if t == u])
            for u in SIZES
            if m == "0" or u != "bbob"
        },
        passed=all(net(b["paired"][s]) > 0 for b in batches for s in req)
        and (
            m != "0" or arm != "main" or all(b["need_return"][1] > 0 for b in batches)
        ),
    )


def summarize(table):
    out = {
        mode: {a: evaluate(table, str(i), a) for a in ("main", "cut", "bare")}
        for i, mode in enumerate(("native", "mirror"))
    }
    out["passed"] = all(z["passed"] for k, r in out.items() for z in r.values())
    out["ablation"] = {
        str(i): {
            k: count(
                x[k] for (t, s), rows in table.items() if s[-1] == str(i) for x in rows
            )
            for k in ("front", "router")
        }
        for i in range(2)
    }
    return out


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
    p = ROOT / "retest45.json"
    if not p.exists():
        p.write_bytes((json.dumps(r, indent=1, sort_keys=True) + "\n").encode())
    assert r == load(p)
    print("RETEST45", r["passed"], r["native"]["main"]["total"]["paired"]["old"])
