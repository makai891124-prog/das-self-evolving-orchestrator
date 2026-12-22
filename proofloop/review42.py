"""Audit paired judgments independently of the controller and numerical packages."""

from .review39 import count, ROOT, load
from collections import Counter, defaultdict
from hashlib import sha256
import json

L = ROOT / "resolve42"
SIZES = dict(
    bits=25,
    bbob=24,
    cuts=8,
    digits=10,
    iris=10,
    independent=8,
    matching=8,
    regression=8,
)
PRIMARY = ["rank", "single"]


def net(z):
    return z[0] - z[1]


def fingerprint(x):
    return sha256(
        json.dumps(x, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def check(r):
    assert 0 < r["prefix"] <= 36 and 0 < r["bare_prefix"] <= 36
    assert len(r["moves"]) + r["prefix"] == 54 and set(r["moves"]) <= set(range(7))
    e = Counter(r["effects"])
    assert (
        min(e.values()) >= 0
        and e["alias"] <= e["preserve"]
        and e["fallback"] <= e["blocked"]
    )
    assert sum(e[k] for k in ["preserve", "blocked", "depart"]) == len(r["moves"])
    d = r["delta"]
    t = r["relative"]
    assert d["stage4"] == 0 and t["stage4"] == d["rank"] and t["rank"] == 0
    p, q = r["laws"]
    assert p in (1, 3) and q == (1 if r["mid"] <= 1 else 3)
    assert r["final"][p] == 0 and r["final"][q] == d["stay"]
    assert d["stay"] == d[["rank", "stable", "commit", "predict"][p]]
    assert d["oracle"] <= min(0, d["stay"])
    if p == q:
        assert d["stay"] == 0
        assert d["oracle"] == -max(r["final"])
    if r["local"]["stay"] == 1:
        assert d["local"] >= d["stay"]
    if r["local"]["stay"] == -1:
        assert d["local"] <= d["stay"]
    for k in d:
        if t[k] == 1:
            assert d["rank"] >= d[k]
        if t[k] == -1:
            assert d["rank"] <= d[k]


def change(r):
    return r["laws"][0] != r["laws"][1]


def aggregate(a):
    effects = Counter()
    for x in a:
        effects.update(x["effects"])
    return dict(
        n=len(a),
        budget=len(a) // 4 * 234,
        effects=effects,
        paired={k: count(r["delta"][k] for r in a) for k in a[0]["delta"]},
        relative={k: count(r["relative"][k] for r in a) for k in a[0]["relative"]},
        replaced={
            k: count(x[k] for x in a)
            for k in ("withdraw", "withdraw_single", "prefix_change", "rank_change")
        },
        transitions={
            str(i)
            + ">"
            + str(j): count(r["delta"]["stay"] for r in a if r["laws"] == [i, j])
            for i in (1, 3)
            for j in (1, 3)
        },
        altered=count(r["delta"]["stay"] for r in a if change(r)),
        protected=count(
            r["delta"]["local"]
            for r in a
            if r["local"]["commit"] == 1 and r["local"]["stable"] == -1
        ),
        lost_win=count(
            r["delta"]["local"] for r in a if r["local"]["stay"] == 1 and change(r)
        ),
        rescue=count(
            r["delta"]["local"] for r in a if r["local"]["stay"] == -1 and change(r)
        ),
        missed=sum(not change(r) and max(r["final"]) == 1 for r in a),
        unused=sum(max(r["final"]) > 0 for r in a),
        rejected=count(r["delta"]["inverted"] for r in a if not change(r)),
    )


def audit(verify=True):
    checked = {}
    if verify:
        for batch in load(L / "remote.json").values():
            for t, k, h in batch:
                assert (t, k) not in checked
                checked[t, k] = h
        assert len(checked) == 60
    output = {}
    repeats = load(ROOT / "replicates42.json")
    samples = []
    for side, label in enumerate(["native", "mirror"]):
        domains = defaultdict(list)
        batches = defaultdict(list)
        examples = {}
        family = defaultdict(list)
        for t, n in SIZES.items():
            if side and t == "bbob":
                continue
            for b in (0, 1):
                data = load(L / f"{t}{b}.json")
                assert set(data) == {
                    f"{b}_{o}_{m}"
                    for o in (0, 1)
                    for m in range(1 if t == "bbob" else 2)
                }
                for off in (0, 1):
                    k = f"{b}_{off}_{side}"
                    rows = data[k]
                    assert [(r["i"], r["j"]) for r in rows] == [
                        (i, j) for i in range(n) for j in range(4)
                    ]
                    if verify:
                        assert checked.pop((t, k)) == fingerprint(rows), (t, k)
                    batches[k].extend(rows)
                    domains[t].extend(rows)
                    if side == 0:
                        extra = repeats[t + str(b)][k]
                        for r, z in zip(rows, extra, strict=True):
                            assert (z["i"], z["j"]) == (r["i"], r["j"]) and z["stages"][
                                -1
                            ] == r["delta"]["single"]
                            assert (
                                len(z["reps"]) == 10
                                and z["calls"] % (54 - r["prefix"]) == 0
                            )
                        samples.extend(extra)
                    for r in rows:
                        check(r)
                        family[t, b, r["i"]].append(r)
                        for reason, condition in [
                            (
                                "disaster",
                                change(r)
                                and r["local"]["stay"] == 1
                                and r["delta"]["local"] == -1,
                            ),
                            (
                                "rescue",
                                change(r)
                                and r["local"]["stay"] == -1
                                and r["delta"]["local"] == 1,
                            ),
                            ("miss", not change(r) and max(r["final"]) == 1),
                            (
                                "protected",
                                not change(r) and r["delta"]["inverted"] == 1,
                            ),
                        ]:
                            if condition:
                                examples.setdefault(
                                    reason + "_" + t, [t, k, r["i"], r["j"]]
                                )
        assert all(len(a) == 8 for a in family.values())
        d = {k: aggregate(a) for k, a in domains.items()}
        allrows = [r for a in domains.values() for r in a]
        total = aggregate(allrows)
        robustness = {}
        for key, z in total["paired"].items():

            def paired(t):
                return d[t]["paired"][key]

            robustness[key] = dict(
                omit={t: [i - j for i, j in zip(z, paired(t))] for t in d},
                macro_pp=round(
                    100 * sum(net(paired(t)) / d[t]["n"] for t in d) / len(d), 6
                ),
                groups=count(
                    (n > 0) - (n < 0)
                    for n in [sum(r["delta"][key] for r in a) for a in family.values()]
                ),
            )
        output[label] = dict(
            all=total,
            domains=d,
            blocks={k: aggregate(a) for k, a in batches.items()},
            robustness=robustness,
            examples=examples,
        )
    assert not checked
    a = output["native"]
    b = output["mirror"]
    checks = {}
    for key in PRIMARY:
        v = a["robustness"][key]
        checks[key] = dict(
            blocks=all(net(m["paired"][key]) > 0 for m in a["blocks"].values()),
            mirror=net(b["all"]["paired"][key]) > 0,
            withdraw=net(
                a["all"]["replaced"]["withdraw" if key == "rank" else "withdraw_single"]
            )
            > 0,
            omit=all(net(w) > 0 for w in v["omit"].values()),
            macro=v["macro_pp"] > 0,
        )

    def strict(keys):
        return all(net(m["all"]["paired"][k]) > 0 for m in (a, b) for k in keys)

    stage = dict(
        rank=[a["all"]["relative"][f"stage{i}"] for i in range(1, 5)],
        single=[count(x["stages"][i] for x in samples) for i in range(4)],
    )
    main = all(all(d.values()) for d in checks.values())
    novel = all(
        net(a["domains"][t]["paired"][k]) > 0
        for t in ("matching", "regression")
        for k in PRIMARY
    )
    sustained = main and all(net(s) > 0 for group in stage.values() for s in group)
    solver = (
        sustained
        and all(
            net(t["paired"][k]) >= 0 for t in a["domains"].values() for k in PRIMARY
        )
        and all(
            net(t["paired"][k]) > 0
            for t in a["blocks"].values()
            for k in ["local", "retry", "stable", "predict", "simple"]
        )
    )
    repeats = [
        {
            label: count(x["reps"][i][j] for x in samples)
            for j, label in enumerate(
                ["memory", "rank", "single", "bare_rank", "bare_single"]
            )
        }
        for i in range(10)
    ]
    return dict(
        **output,
        replication=repeats,
        extra_calls=sum(x["calls"] for x in samples),
        stages=stage,
        checks=checks,
        main=main,
        sustained=sustained,
        novel=novel,
        solver=solver,
        revision=strict(["stay", "inverted"]),
        memory=strict(["transfer", "issue"]),
    )


if __name__ == "__main__":
    d = audit()
    path = ROOT / "review42.json"
    if not path.exists():
        path.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert load(path) == d
    print(d["checks"], d["stages"], d["revision"], d["memory"], d["solver"])
