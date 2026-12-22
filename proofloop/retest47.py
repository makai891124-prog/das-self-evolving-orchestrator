"""Independent audit of the follow-up trial. Uses no numerical or controller code."""

from .review47 import (
    ROOT,
    load,
    count,
    net,
    fingerprint,
    sha256,
    ARMS,
    TAGS,
    duel,
    json,
)

Q = ROOT / "branch47"
PRIMARY = ("old", "early", "late", "v47_real", "v47_v46b", "single", "local", "retry")
INFO = ("past", "current", "mask1", "mask2")


def check(row):
    h = row["sig"]
    d = row["delta"]
    g = row["guard"]
    ids = row["id"]
    w = int(row["win"], 16)
    assert 0 < row["prefix"] <= 36 and row["real_cost"] == row["shadow_cost"] == 54
    assert 0 <= w < 1 << 900 and row["timing"] == duel(w, 1, 2)
    assert (
        5 <= row["calls"] <= 22
        if row["eligible"]
        else not h and not w and row["calls"] == 0
    )
    assert set(h) <= {"1", "2"}
    for k, s in h.items():
        assert len(s) == (279 if k == "1" else 321)
        assert s[186:279] == [a - b for a, b in zip(s[93:186], s[:93])]
        assert s[17 + 93]
        if k == "1":
            assert s[:93] == s[93:186]
    for a in [1, 2]:
        if str(a) not in h:
            assert not duel(w, a, 0)
    if len(h) == 2:
        assert h["1"][:93] == h["2"][:93]
    early = "1" in h and h["1"][30] > 26
    late = "2" in h and h["2"][295] * h["2"][307] > 7
    assert ids["guard"] == ids["old"] == ids["constant"] == 0
    assert (
        ids["built"]
        == ids["no_code"]
        == ids["mask0"]
        == (1 if early else (2 if late else 0))
    )
    assert ids["mask1"] == ids["mask2"] == int(early)
    assert (
        set(d) == set(g) == set(ids) | {"local", "retry", "single", "rank", "predict"}
    )
    for k, i in ids.items():
        assert i in range(30)
        assert d[k] == duel(w, ids["built"], i) and g[k] == duel(w, 0, i)
    for k in d:
        assert d[k] in (-1, 0, 1) and g[k] in (-1, 0, 1)
        assert d[k] * (g[k] + d["old"]) >= 0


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
                assert len(rows) == 12
                for i, x in enumerate(rows):
                    assert divmod(i, 4) == (x["i"], x["j"])
                    assert x["cut"]["prefix"] == x["bare"]["prefix"]
                    for a in ARMS:
                        check(x[a])
                table[t, k] = rows
                stamps[t, k] = fingerprint(rows)
    return table, stamps


def profile(rows):
    def tally(key):
        return {k: count(r[key][k] for r in rows) for k in rows[0][key]}

    def v47diff(row, name):
        return duel(int(row["win"], 16), row["id"]["v47_real"], row["id"][name])

    return dict(
        n=len(rows),
        eligible=sum(r["eligible"] for r in rows),
        splits=[
            sum(set(r["sig"]) == set(keys) for r in rows)
            for keys in ("", "1", "2", "12")
        ],
        executed=[sum(r["id"]["built"] == j for r in rows) for j in range(3)],
        informed=sum("2" in r["sig"] and r["id"]["built"] != 1 for r in rows),
        informative=sum(
            "2" in r["sig"] and r["id"]["built"] != 1 and r["guard"]["late"] != 0
            for r in rows
        ),
        v47={
            k: count(v47diff(r, k) for r in rows)
            for k in ("old", "v47_blind", "v47_withdraw", "v47_v46b")
        },
        paired=tally("delta"),
        guard=tally("guard"),
        timing={
            k: count(r["timing"] * (1 if r["id"][k] == 1 else -1) for r in rows)
            for k in ("early", "late", "v47_timing", "v47_v46b")
        },
    )


def grade(table, mode, arm):
    records = [
        (t, k, x[arm]) for (t, k), rows in table.items() if k[-1] == mode for x in rows
    ]
    batches = [profile([r for t, k, r in records if k[0] == b]) for b in "01"]
    info = all(net(z["paired"][k]) > 0 for z in batches for k in INFO)
    targets = PRIMARY + (INFO if mode == "0" and arm == "main" else ())
    failures = [[k for k in targets if net(z["paired"][k]) <= 0] for z in batches]
    return dict(
        batches=batches,
        total=profile([r for t, k, r in records]),
        domains={
            tag: profile([r for t, k, r in records if t == tag])
            for tag in TAGS
            if mode == "0" or tag != "bbob"
        },
        passed=not any(failures),
        evidence=info,
        failed=failures,
    )


def run():
    table, stamps = unpack()
    remote = load(Q / "remote.json")
    pairs = [(t, k, d) for group in remote.values() for t, k, d in group]
    assert (
        len(remote) == 24
        and len(stamps) == len(pairs) == 92
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    result = {
        m: {a: grade(table, str(i), a) for a in ARMS}
        for i, m in enumerate(("native", "mirror"))
    }
    result["passed"] = all(x["passed"] for z in result.values() for x in z.values())
    result["guard_margin"] = [
        net(b["guard"]["built"]) for b in result["native"]["main"]["batches"]
    ]
    result["withdrawal"] = {
        m: {
            key: count(
                r[key]
                for (t, k), rows in table.items()
                if k[-1] == str(i)
                for r in rows
            )
            for key in ("front", "router")
        }
        for i, m in enumerate(("native", "mirror"))
    }
    rows = [x for group in table.values() for x in group]
    assert len(rows) == 1104
    costs = dict(
        priors=len(rows) // 4 * 18,
        prefixes=sum(r[a]["prefix"] for r in rows for a in ("main", "cut")),
        tails=sum(54 - r[a]["prefix"] for r in rows for a in ARMS),
        audit=sum(r[a]["calls"] for r in rows for a in ARMS),
    )
    costs["shadow"] = costs["tails"]
    costs["references"] = 5 * costs["tails"]
    result["account"] = dict(**costs, total=sum(costs.values()))
    return result


if __name__ == "__main__":
    result = run()
    path = ROOT / "retest47.json"
    if not path.exists():
        path.write_bytes((json.dumps(result, sort_keys=True, indent=1) + "\n").encode())
    assert result == load(path)
    print(
        "RETEST47", result["passed"], result["native"]["main"]["total"]["paired"]["old"]
    )
