"""Independent follow-up checks. Read only the second freeze and its paired receipts."""

from .review42 import ROOT, load, net, count, fingerprint
from hashlib import sha256
from collections import Counter
import json

Q = ROOT / "reopen44"
TAGS = ["bits", "bbob", "cuts", "iris", "regression", "wmodel", "star", "bicluster"]


def check(x):
    a = x["a"]
    assert a in range(5) and a == x["stages"][-1] and len(x["stages"]) == 5
    assert x["n"] == x["prefix"] + (54 - x["prefix"]) // 2
    assert len(x["m"]) == len(x["rank"]) == 49 - x["n"] and set(x["m"]) <= {0, 1}
    assert x["hidden_gain"] == sum(
        int(not b and k < 0) for k, b in zip(x["rank"], x["m"])
    )
    assert len(x["reachable"]) == len(x["effect"]) == 5
    assert x["reachable"][0] == x["effect"][0] == 0
    assert (
        x["reachable"][a] == x["delta"]["old"]
        and x["effect"][a] == x["delta"]["visible"]
    )
    if not a:
        assert all(x["m"]) and x["changed"] == 0
    if not x["hidden_gain"]:
        assert not x["lost"] and not x["delta"]["protect"]
    if all(x["m"]):
        assert not x["moved"]
    if not x["moved"]:
        assert not x["effect"][a]
    if not x["changed"]:
        assert not x["delta"]["old"]
    return True


def unpack():
    for k, d in load(Q / "seal.json").items():
        assert sha256((ROOT / k).read_bytes().replace(b"\r\n", b"\n")).hexdigest() == d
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
                    for arm in ("main", "bare"):
                        check(x[arm])
                stamps[t, k] = fingerprint(rows)
                table[t, k] = rows
    assert len(stamps) == 60
    return table, stamps


def stats(rows):
    operator = [x for x in rows if x["a"]]
    hidden = [x for x in rows if not all(x["m"])]
    strong = [x for x in rows if x["hidden_gain"]]

    def positive(x):
        return any(a > 0 and b > 0 for a, b in zip(x["reachable"], x["effect"]))

    return dict(
        n=len(rows),
        calls=len(rows) // 4 * 234,
        acted=len(operator),
        hidden=len(hidden),
        choices=dict(Counter(str(x["a"]) for x in rows)),
        changed=sum(x["changed"] for x in rows),
        direct=sum(x["moved"] for x in rows),
        hid_improvement=len(strong),
        hid_best=sum(x["lost"] for x in rows),
        paired={k: count(x["delta"][k] for x in rows) for k in rows[0]["delta"]},
        possible=sum(max(x["reachable"]) > 0 for x in rows),
        possible_pure=sum(positive(x) for x in rows),
        missed=sum(max(x["reachable"]) > 0 and x["delta"]["old"] < 1 for x in rows),
        converted=sum(
            x["delta"]["old"] > 0 and x["delta"]["visible"] > 0 for x in rows
        ),
        per_offer=[count(x["reachable"][j] for x in rows) for j in range(1, 5)],
        per_offer_effect=[count(x["effect"][j] for x in rows) for j in range(1, 5)],
        timeline=[
            count(x["reachable"][x["stages"][j]] for x in rows) for j in range(5)
        ],
    )


def evaluate(table, m, arm):
    p = {(t, k): [x[arm] for x in xs] for (t, k), xs in table.items() if k.endswith(m)}
    tags = sorted({t for t, k in p})
    blocks = {
        k: stats([r for (u, h), rs in p.items() if h == k for r in rs])
        for k in sorted(set(k for t, k in p))
    }
    by = {t: stats([r for (u, h), rs in p.items() if t == u for r in rs]) for t in tags}
    return dict(
        blocks=blocks,
        domains=by,
        total=stats([r for group in p.values() for r in group]),
        passed=all(
            net(j["paired"][q]) > 0
            for j in blocks.values()
            for q in ("old", "first", "visible", "protect", "single")
        ),
    )


def run():
    table, stamps = unpack()
    remote = load(Q / "remote.json")
    pairs = [(t, k, d) for group in remote.values() for t, k, d in group]
    assert (
        len(remote) == 16
        and len(pairs) == 60
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    result = {
        mode: {arm: evaluate(table, str(i), arm) for arm in ("main", "bare")}
        for i, mode in enumerate(["native", "mirror"])
    }
    result["passed"] = all(v["passed"] for row in result.values() for v in row.values())
    return result


if __name__ == "__main__":
    r = run()
    p = ROOT / "retest44.json"
    if not p.exists():
        p.write_bytes((json.dumps(r, indent=1, sort_keys=True) + "\n").encode())
    assert r == load(p)
    print("RETEST44", r["passed"])
