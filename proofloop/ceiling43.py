"""Post-hoc opportunity bounds, independent of the learned model. No fitting or new labels."""

from .review43 import extract, sign, count, ROOT, load, json

_, data = extract()


def end(r):
    i, j = divmod(r["plan"], 4)
    q = r["q"]
    v = r["score"]
    pivot = v[5 * q]
    w = sign(v[4 * i + j] - pivot)
    same = sign(max(v[4 * i : 4 * i + 4]) - pivot)
    anywin = sign(max(v) - pivot)
    clean = [
        p
        for p in range(16)
        if not r["fallback"][p] and r["counts"][p // 4]["viable"][p % 4]
    ]
    assert w <= same <= anywin

    def support(t):
        return {k for k in range(4) if t * 4 + k in clean}

    def expands(t):
        return support(q) < support(t)

    def stable(t):
        return (
            expands(t)
            and min(r["counts"][t]["versus"]) >= 0
            and max(r["counts"][t]["versus"]) > 0
        )

    def extra(t):
        return stable(t) and r["counts"][t]["clean"] > r["counts"][q]["clean"]

    return dict(
        expands=expands(i),
        stable=stable(i),
        strict=extra(i),
        available=any(extra(t) for t in range(4)),
        uses_extra=extra(i) and j in support(i) - support(q),
        comparable=support(i) > support(q)
        or support(i) < support(q)
        or support(i) == support(q),
        win=w,
        tail=same,
        full=anywin,
        middle=i != q,
        clean=int(bool(clean)),
        chosen_clean=int(any(p // 4 == i for p in clean)),
        actual_clean=int(r["plan"] in clean),
    )


def calc(a):
    rows = [end(r) for r in a]
    lost = [x for x in rows if x["win"] == -1]
    return dict(
        extended=sum(x["expands"] for x in rows),
        incomparable=sum(not x["comparable"] for x in rows),
        dominates=sum(x["stable"] for x in rows),
        strict=sum(x["strict"] for x in rows),
        exists=sum(x["available"] for x in rows),
        adopted=sum(x["uses_extra"] for x in rows),
        strict_outcome=count(x["win"] for x in rows if x["strict"]),
        n=len(rows),
        actual=count(x["win"] for x in rows),
        last=count(x["tail"] for x in rows),
        both=count(x["full"] for x in rows),
        lost=len(lost),
        tail_after_loss=count(x["tail"] for x in lost),
        missed_earlier=sum(x["tail"] < 1 and x["full"] == 1 for x in lost),
        clean_ladder=[
            sum(x[k] for x in rows) for k in ["clean", "chosen_clean", "actual_clean"]
        ],
    )


result = {}
for mode in ["0", "1"]:
    for arm in ["main", "bare"]:
        allrows = [
            x[arm] for (t, k), grp in data.items() if k.endswith(mode) for x in grp
        ]
        sub = [r for r in allrows if r["plan"] // 4 != r["q"]]
        z = dict(full=calc(allrows), middle_changed=calc(sub))
        assert (
            z["full"]["lost"]
            == z["full"]["tail_after_loss"][0]
            + z["full"]["tail_after_loss"][1]
            + z["full"]["tail_after_loss"][2]
        )
        result[mode + "_" + arm] = z
        print(mode, arm, z["full"])
path = ROOT / "ceiling43.json"
if not path.exists():
    path.write_bytes((json.dumps(result, indent=1) + "\n").encode())
assert result == load(path)
