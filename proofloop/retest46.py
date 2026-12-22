"""Independent check of frozen early/late assignments and their costs."""

from .review46 import (
    ROOT,
    load,
    net,
    count,
    fingerprint,
    sha256,
    ALL,
    value,
    bound,
    TAGS,
    ARMS,
    Counter,
    defaultdict,
    json,
)
from fractions import Fraction

Q = ROOT / "scope46"
EARLY = "at0m1"
LATE = "at3m1"
PRIMARY = ("old", EARLY, LATE, "v45b", "shared", "single")
SIMPLE = ("policy_reverse", "policy_different", "policy_views", "policy_original")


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
    assert d["policy_net"] == rel["old"] == 0 and d["old"] == rel["policy_net"]
    for k, z in x["choices"].items():
        assert c["policy_" + k] == c[z]
    assert c["policy_tools_off"] == c["policy_net"] == c["policy_turn4"]
    if min(x["r"]) >= 0:
        assert (
            not any(c.values())
            and x["calls"] == w == l == 0
            and x["paths"] == 1
            and not x["root"]
        )
    else:
        assert 5 <= x["calls"] <= 1364 and x["paths"] <= 1024
        q = x["root"]
        assert len(q) == 93 and q[:3] == [x["law"], len(x["r"]), min(x["r"])]
        assert c["clock"] == 68 and c["read"] == 0
        for i in range(5):
            for m in (1, 2, 3):
                assert c[f"at{i}m{m}"] == m * 4 ** (4 - i)
        for k, cond in [
            ("net", q[39] > 16),
            ("reverse", q[39] <= 16),
            ("different", q[17]),
            ("views", q[16] > 1),
            ("original", q[30] > 16),
        ]:
            assert c["policy_" + k] == (256 if cond else 4)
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
                assert len(rows) == 12
                for i, x in enumerate(rows):
                    assert divmod(i, 4) == (x["i"], x["j"])
                    assert x["cut"]["prefix"] == x["bare"]["prefix"]
                    for a in ARMS:
                        check(x[a])
                table[t, k] = rows
                stamps[t, k] = fingerprint(rows)
    return table, stamps


def timing(x):
    if not x["root"]:
        return 0
    return x["delta"]["policy_reverse"] * (1 if x["root"][39] > 16 else -1)


def profile(rows):
    def upper(x, k, i):
        c = x["codes"][k] if type(k) == str else k
        return bound(int(x["win"], 16), int(x["loss"], 16), c, i)

    def first(k):
        return count(upper(x, k, 1) for x in rows)

    fixed = [first(i * 256) for i in range(4)]
    trace = [count(upper(x, "policy_net", i) for x in rows) for i in range(6)]
    assert all(q[0] >= z[0] and q[1] <= z[1] for q, z in zip(trace, trace[1:]))
    assert trace[5] == count(x["delta"]["old"] for x in rows)
    details = {}
    for name, selector in [
        ("high", lambda x: x["root"][39] > 16),
        ("low", lambda x: x["root"][39] <= 16),
        ("alias", lambda x: x["root"][16] == 1),
        ("distinct", lambda x: x["root"][17]),
    ]:
        xs = [x for x in rows if x["root"] and selector(x)]
        details[name] = dict(
            early_versus_late=count(map(timing, xs)),
            deployed=count(x["delta"]["old"] for x in xs),
        )
    return dict(
        n=len(rows),
        budget=len(rows) // 4 * 234,
        eligible=sum(bool(x["root"]) for x in rows),
        extra=sum(x["calls"] for x in rows),
        trace=trace,
        fixed=fixed,
        fixed_margin=net(trace[1]) - max(map(net, fixed)),
        changed=sum(bool(x["leaf"]["policy_net"]) for x in rows),
        details=details,
        paired={k: count(x["delta"][k] for x in rows) for k in rows[0]["delta"]},
        relative={
            k: count(x["relative"][k] for x in rows) for k in rows[0]["relative"]
        },
    )


def shuffle(rows):
    blocks = defaultdict(list)
    for t, k, x in rows:
        if x["root"]:
            blocks[t, k, x["law"]].append(x)
    actual = 0
    expected = Fraction(0)
    for block in blocks.values():
        actual += sum(x["delta"]["old"] for x in block)
        a = sum(x["root"][39] > 16 for x in block)
        n = len(block)
        expected += Fraction(
            sum(
                a * x["relative"][EARLY] + (n - a) * x["relative"][LATE] for x in block
            ),
            n,
        )
    return dict(
        actual=actual, expected=str(expected), change=round(float(actual - expected), 4)
    )


def evaluate(table, mode, arm):
    rows = [
        (t, k, x[arm])
        for (t, k), group in table.items()
        if k[-1] == mode
        for x in group
    ]
    batches = [profile([x for t, k, x in rows if k[0] == b]) for b in "01"]
    domains = {
        tag: profile([x for t, k, x in rows if t == tag])
        for tag in TAGS
        if tag != "bbob" or mode == "0"
    }
    passed = all(net(z["paired"][k]) > 0 for z in batches for k in PRIMARY)
    if mode == "0" and arm == "main":
        passed = passed and all(
            z["fixed_margin"] > 0 and all(net(z["paired"][k]) > 0 for k in SIMPLE)
            for z in batches
        )
    return dict(
        total=profile([x for t, k, x in rows]),
        batches=batches,
        domains=domains,
        passed=passed,
        shuffle=shuffle(rows),
        designs={
            f"{b}_{o}": profile([x for t, k, x in rows if k[0] == b and k[2] == o])
            for b in "01"
            for o in "01"
        },
    )


def run():
    table, stamps = unpack()
    remote = load(Q / "remote.json")
    pairs = [(t, k, d) for group in remote.values() for t, k, d in group]
    assert (
        len(remote) == 22
        and len(stamps) == len(pairs) == 84
        and {(t, k): d for t, k, d in pairs} == stamps
    )
    result = {
        mode: {arm: evaluate(table, str(i), arm) for arm in ARMS}
        for i, mode in enumerate(("native", "mirror"))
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
    costs = dict(
        priors=len(rows) // 4 * 18,
        prefixes=sum(x[arm]["prefix"] for x in rows for arm in ("main", "cut")),
        tails=sum(54 - x[arm]["prefix"] for x in rows for arm in ARMS),
        trees=sum(x[arm]["calls"] for x in rows for arm in ARMS),
    )
    costs["references"] = 7 * costs["tails"]
    result["account"] = dict(**costs, total=sum(costs.values()))
    return result


if __name__ == "__main__":
    result = run()
    p = ROOT / "retest46.json"
    if not p.exists():
        p.write_bytes((json.dumps(result, sort_keys=True, indent=1) + "\n").encode())
    assert load(p) == result
    print(
        "FOLLOW46", result["passed"], result["native"]["main"]["total"]["paired"]["old"]
    )
