"""Check all paired decisions and sealed ledgers using only Python's standard library."""

from .review46 import ROOT, load, count, net, fingerprint, sha256, ARMS, TAGS as T
from .exchange47 import duel
import json

Q = ROOT / "query47"
TAGS = T + ["maxflow"]
PRIMARY = ("old", "early", "late", "v46", "v46b", "single", "local", "retry")
INFO = ("withdraw", "blind", "refit", "always")
OPTION = ("unassisted",)


def check(row):
    x, r, p, n = row["x"], row["r"], row["prefix"], row["n"]
    assert 0 < p <= 36 and n == p + (54 - p) // 2 and len(r) == 49 - n
    assert row["law"] in range(4) and bool(x) == (min(r) < 0)
    y = row["y"]
    h = row["hits"]
    d = row["delta"]
    rel = row["relative"]
    ids = row["id"]
    w = int(row["win"], 16)
    assert 0 <= w < 1 << 900 and len(y) == len(h) == len(row["ranks"]) == 30
    assert not any(h[:3]) and set(h) <= {0, 1} and len(row["obs"]) == 10
    assert (
        set(d)
        == set(rel)
        == set(ids) | {"v46", "rank", "predict", "single", "local", "retry"}
    )
    assert ids["real"] == ids["turn3"]
    assert row["el"] == duel(w, 1, 2)
    if x:
        assert len(x) == 93 and x[:3] == [row["law"], len(r), min(r)]
        assert 5 <= row["calls"] <= 22 and h[3] == h[5] == h[7] == 1
        assert [len(z) for z in row["obs"]] == [0] + 9 * [12]
        a = 1 if x[41] > 19 else 0
        u = row["obs"][1]
        z = int(u[0] < min(r)) + int(u[1] > 0) + int(u[2] > 0) + int(u[3] > 0)
        second = 5 if u[9] + z > 2 else 3
        assert ids["withdraw"] == a and ids["always"] == second
        assert ids["real"] == (second if x[48] <= 24 else a)
        assert ids["v46b"] == (1 if x[39] > 16 else 2)
        assert ids["timing"] == (1 if x[4] > 2 else 2)
        assert not (ids["real"] // 3 and not h[ids["real"]])
    else:
        assert not w and row["calls"] == 0 and not any(h)
        assert row["obs"] == [[] for _ in range(10)]
        assert not any(i for k, i in ids.items() if k not in ("early", "late"))
    assert ids["early"] == 1 and ids["late"] == 2 and ids["old"] == 0
    mask = (1 << 30) - 1
    for i in range(30):
        assert y[i] == duel(w, i, 0)
        assert sum((w >> (30 * j + i)) & 1 for j in range(30)) == row["ranks"][i]
        assert not (w >> (31 * i)) & 1
        if h[i]:
            assert ((w >> (30 * i)) & mask) == ((w >> (30 * (i % 3))) & mask)
    for k, i in ids.items():
        assert i in range(30) and rel[k] == y[i] and d[k] == duel(w, ids["real"], i)
    for k in rel:
        assert (
            rel[k] in (-1, 0, 1)
            and d[k] in (-1, 0, 1)
            and d[k] * (d["old"] - rel[k]) >= 0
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


def opportunities(rows):
    # Signed change to the maximum attainable class against the fixed full reader.
    def diff(a, b):
        return int(a > b) - int(a < b)

    def cap(r, q):
        return max(r["y"][3 * q : 3 * q + 3])

    def availability(r):
        return cap(r, r["id"]["real"] // 3)

    return dict(
        n=len(rows),
        best=count(max(r["y"]) for r in rows),
        before=count(cap(r, 0) for r in rows),
        after=count(map(availability, rows)),
        lost=sum(cap(r, 0) > availability(r) for r in rows),
        gained=sum(cap(r, 0) < availability(r) for r in rows),
        missed=sum(availability(r) > r["delta"]["old"] for r in rows),
        evicted=sum(r["hits"][4] == 0 for r in rows),
        cost_vs_early=count(duel(int(r["win"], 16), 4, 1) for r in rows),
        menu_cost=count(
            duel(int(r["win"], 16), r["id"]["extra"], r["id"]["extra"] % 3)
            for r in rows
            if r["id"]["extra"] >= 3
        ),
        menu_cap=count(
            diff(cap(r, r["id"]["extra"] // 3), cap(r, 0))
            for r in rows
            if r["id"]["extra"] >= 3
        ),
        changed=sum(r["id"]["real"] % 3 != r["id"]["withdraw"] % 3 for r in rows),
        up_both=sum(min(r["delta"]["blind"], r["delta"]["withdraw"]) > 0 for r in rows),
        down_either=sum(
            min(r["delta"]["blind"], r["delta"]["withdraw"]) < 0 for r in rows
        ),
    )


def profile(rows):
    def tally(key):
        return {k: count(r[key][k] for r in rows) for k in rows[0][key]}

    informed = [r for r in rows if r["id"]["real"] >= 3]
    return dict(
        n=len(rows),
        eligible=sum(bool(r["x"]) for r in rows),
        paid=opportunities(informed),
        late=sum(r["id"]["real"] == 5 for r in rows),
        paired=tally("delta"),
        vs_full=tally("relative"),
        timing={
            k: count(r["el"] * (1 if r["id"][k] == 1 else -1) for r in rows)
            for k in ("early", "late", "v46b", "timing")
        },
    )


def grade(table, mode, arm):
    records = [
        (t, k, x[arm]) for (t, k), rows in table.items() if k[-1] == mode for x in rows
    ]
    batches = [profile([r for t, k, r in records if k[0] == b]) for b in "01"]
    info = all(net(z["paired"][k]) > 0 for z in batches for k in INFO)
    targets = PRIMARY + (INFO + OPTION if mode == "0" and arm == "main" else ())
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
    assert len(rows) == 1472
    costs = dict(
        priors=len(rows) // 4 * 18,
        prefixes=sum(r[a]["prefix"] for r in rows for a in ("main", "cut")),
        tails=sum(54 - r[a]["prefix"] for r in rows for a in ARMS),
        audit=sum(r[a]["calls"] for r in rows for a in ARMS),
    )
    costs["references"] = 7 * costs["tails"]
    result["account"] = dict(**costs, total=sum(costs.values()))
    return result


if __name__ == "__main__":
    result = run()
    path = ROOT / "review47.json"
    if not path.exists():
        path.write_bytes((json.dumps(result, sort_keys=True, indent=1) + "\n").encode())
    assert result == load(path)
    print(
        "REVIEW47", result["passed"], result["native"]["main"]["total"]["paired"]["old"]
    )
