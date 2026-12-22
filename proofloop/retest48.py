"""Independent confirmation of the selected execution paths and the value of adapting."""

from .review48 import ROOT, load, net, count, sha256, fingerprint, ARMS, TAGS, json
from . import review48 as first, calibration48 as c
from collections import defaultdict
from unittest.mock import patch

Q = ROOT / "option48"
PRIMARY = ("read", "real", "previous", "start", "stump", "local", "retry")
INFO = ("blind", "single")


def check(z):
    first.check(z)
    ids = z["chosen"]
    p = z["plans"]
    d = z["duels"]
    r = z["rel"]
    assert (
        ids["active"]
        == ids["direct"]
        == ids["blind"]
        == ids["single"]
        == z["id"]["direct"]
    )
    assert ids["active"] == ids["step7"]
    assert set(d) == set(ids) | {"local", "retry", "stump"}
    if z["s"]:
        x = z["s"]
        assert p["forceF"] == (5 if x[134] > 18 else 0)
        assert p["forceL"] == (7 if x[77] <= -16 else 1)
        for k, g in p.items():
            assert g in range(8)
            firstpoint = g if g < 2 else (g - 2) if g < 4 else (g - 4) // 2
            improved = r[1 + 2 * firstpoint][0]
            assert improved in (0, 1)

            def branch(z):
                return (
                    2
                    if (g in (2, 3) or g >= 4 and z == int(g % 2 == 0))
                    else firstpoint
                )

            assert ids[k] == branch(improved)
            if k in ("forceF", "forceL"):
                for j in range(2):
                    assert ids[k + str(j)] == branch(j)
                assert ids[k + "reverse"] == branch(1 - improved)
    else:
        assert all(g == (-1 if z["early"] else 0) for g in p.values())
    for k, i in ids.items():
        assert i in range(4) and d[k] == z["pair"][ids["active"]][i]
    assert set(d.values()) <= {-1, 0, 1}


def profile(rows):
    data = first.profile(rows)
    data["trial1"] = data.pop("paired")
    data["paired"] = {k: count(r["duels"][k] for r in rows) for k in rows[0]["duels"]}
    for name in ("forceF", "forceL"):

        def duel(r, k):
            return r["pair"][r["chosen"][name]][r["chosen"][name + k]]

        scores = {k: count(duel(r, k) for r in rows) for k in ("0", "1", "reverse")}
        data[name] = dict(
            paired=scores,
            contingent=sum(r["plans"][name] >= 4 for r in rows),
            swapped=sum(r["chosen"][name] == 2 for r in rows),
            positive=all(net(x) > 0 for x in scores.values()),
        )
    return data


def calibration(table):
    data = defaultdict(list)
    for (t, key), group in table.items():
        b, o, f = key.split("_")
        for z in group:
            for arm in ARMS:
                r = z[arm]
                s = r["s"]
                R = r["rel"]
                if s:
                    data[arm, o, f].append(((t, b, z["i"]), s, R[4][2], R[5][2]))
    with patch.object(c, "collect", lambda: data):
        obj = c.run()
    obj["total"] = 312
    return obj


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
    result["calibration"] = calibration(table)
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
    assert len(rows) == 1200
    costs = dict(
        priors=len(rows) // 4 * 18,
        prefixes=sum(r[a]["prefix"] for r in rows for a in ("main", "cut")),
        tails=sum(54 - r[a]["prefix"] for r in rows for a in ARMS),
        audit=sum(r[a]["calls"] for r in rows for a in ARMS),
    )
    costs["references"] = 12 * costs["tails"]
    result["account"] = dict(**costs, total=sum(costs.values()))
    return result


if __name__ == "__main__":
    result = run()
    path = ROOT / "retest48.json"
    if not path.exists():
        path.write_bytes((json.dumps(result, sort_keys=True, indent=1) + "\n").encode())
    assert result == load(path)
    print(
        "RETEST48",
        result["passed"],
        result["native"]["main"]["total"]["paired"]["read"],
    )
