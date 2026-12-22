"""Rebuild profits and prices independently of the action controllers."""

from .review47 import ROOT, load, net, count, sha256, fingerprint, ARMS, json
from .calibration48 import TAGS

Q = ROOT / "effect48"
PRIMARY = ("read", "previous", "single", "local", "retry", "direct")
INFO = ("first", "late", "both", "previous", "start", "fixed", "rival")


def check(z):
    x = z["s"]
    rel = z["rel"]
    p = z["pair"]
    d = z["delta"]
    ref = z["relative"]
    ids = z["id"]
    assert 0 < z["prefix"] <= 36 and bool(x) == z["reached"] and not (z["early"] and x)
    for table, n in ((rel, 6), (p, 4)):
        assert len(table) == n and all(len(r) == n for r in table)
        for i, r in enumerate(table):
            for j, v in enumerate(r):
                assert v in (-1, 0, 1) and v == -table[j][i]
    if x:
        assert z["eligible"] and len(x) == 322 and 2 <= z["calls"] <= 4
        assert x[110] and not (x[17] and x[30] > 26)
        assert [u - v for u, v in zip(x[93:186], x[:93])] == x[186:279]
        assert ids["real"] == ids["mixed"] == ids["wave5"] == int(x[134] > 16)
        assert ids["fixed"] == ids["keep5"] == int(x[272] > 23)
        assert ids["rival"] == ids["direct"] == int(x[254] > 2)
        assert ids["previous"] == int(x[295] * x[307] > 7)
        assert ids["start"] == int(x[8] <= 2)
        assert ids["clone"] == int(x[161] > -3)
        assert ids["reverse"] == 1 - ids["real"]
        assert [ids[k] for k in ("first", "late", "both")] == [0, 1, 2]
        assert all(
            rel[i][j] >= 0 for i, j in ((1, 0), (2, 1), (3, 0), (4, 3), (5, 1), (5, 3))
        )
        assert all(rel[5][k] == max(rel[1][k], rel[3][k]) for k in range(6))
        for i, u in enumerate((2, 4, 5)):
            for j, v in enumerate((2, 4, 5)):
                assert p[i][j] == rel[u][v]
    else:
        assert not z["calls"] and not any(map(any, rel))
        assert all(ids[k] == 3 * int(z["early"]) for k in ids if k != "read")
    assert ids["read"] == 0 and set(ref) == set(d) == set(ids) | {
        "local",
        "retry",
        "single",
        "predict",
        "rank",
    }
    for k, i in ids.items():
        assert i in range(4) and ref[k] == p[i][0] and d[k] == p[ids["real"]][i]
    for k in d:
        assert (
            d[k] in (-1, 0, 1)
            and ref[k] in (-1, 0, 1)
            and d[k] * (d["read"] - ref[k]) >= 0
        )


def profile(rows):
    forks = [r for r in rows if r["reached"]]

    def impacts(Z):
        return count(r["rel"][4][2] for r in Z)

    events = {}
    for name in ("real", "previous", "fixed", "start", "joint", "direct", "old_bit"):
        events[name] = dict(
            taken=impacts(r for r in forks if r["id"][name] == 1),
            skipped=impacts(r for r in forks if r["id"][name] == 0),
        )
    return dict(
        n=len(rows),
        eligible=sum(z["eligible"] for z in rows),
        early=sum(z["early"] for z in rows),
        n_forks=len(forks),
        potential=impacts(forks),
        events=events,
        step53=count(z["rel"][3][1] for z in forks),
        reversed=sum(r["rel"][3][1] * r["rel"][4][2] == -1 for r in forks),
        hidden=sum(not r["rel"][3][1] and r["rel"][4][2] != 0 for r in forks),
        lost=sum(min(r["rel"][5][j] for j in [2, 4]) < 0 for r in forks),
        paired={k: count(r["delta"][k] for r in rows) for k in rows[0]["delta"]},
        raw={k: count(r["relative"][k] for r in rows) for k in rows[0]["relative"]},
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
        len(remote) == 26
        and len(stamps) == len(pairs) == 100
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    result = {
        m: {a: grade(table, str(i), a) for a in ARMS}
        for i, m in enumerate(("native", "mirror"))
    }
    result["passed"] = all(x["passed"] for z in result.values() for x in z.values())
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
    assert len(rows) == 1600
    costs = dict(
        priors=len(rows) // 4 * 18,
        prefixes=sum(r[a]["prefix"] for r in rows for a in ("main", "cut")),
        tails=sum(54 - r[a]["prefix"] for r in rows for a in ARMS),
        audit=sum(r[a]["calls"] for r in rows for a in ARMS),
    )
    costs["references"] = 6 * costs["tails"]
    result["account"] = dict(**costs, total=sum(costs.values()))
    return result


if __name__ == "__main__":
    result = run()
    path = ROOT / "review48.json"
    if not path.exists():
        path.write_bytes((json.dumps(result, sort_keys=True, indent=1) + "\n").encode())
    assert result == load(path)
    print(
        "REVIEW48",
        result["passed"],
        result["native"]["main"]["total"]["paired"]["read"],
    )
