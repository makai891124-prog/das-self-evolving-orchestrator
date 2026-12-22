"""Read-only audit of the independently frozen follow-up."""

from .review42 import *

B = ROOT / "reversal42"


def check_again(r, bare):
    p, q = r["laws"]
    assert p in range(4) and q in range(4)
    if bare:
        assert p == 0
    assert (
        1 <= r["prefix"] <= 36
        and r["prefix"] + len(r["moves"]) == 54
        and set(r["moves"]) <= set(range(7))
    )
    effects = Counter(r["effects"])
    assert min(effects.values()) >= 0 and effects["alias"] <= effects["preserve"]
    assert sum(effects[k] for k in ("preserve", "blocked", "depart")) == len(r["moves"])
    assert effects["fallback"] <= effects["blocked"]
    for k in PRIMARY:
        assert len(r["stages"][k]) == 5 and r["stages"][k][-1] == r["delta"][k]
    assert r["options"][p] == 0 and r["options"][q] == r["delta"]["stay"]
    if not p:
        assert r["delta"]["rank"] == r["delta"]["stay"]
        if q == (1 if r["mid"] <= 1 else 3):
            assert r["delta"]["single"] == 0
    if not bare:
        assert (
            r["delta"]["stay"] == r["delta"][["rank", "stable", "commit", "predict"][p]]
        )


def stats(d):
    a = [row["main"] for row in d]
    result = dict(
        n=len(a),
        calls=len(a) // 4 * 234,
        prefix_change=count(r["prefix_change"] for r in d),
    )
    for m in ("main", "bare"):
        rows = [row[m] for row in d]
        effects = Counter()
        plans = Counter()
        for x in rows:
            effects.update(x["effects"])
            plans[">".join(map(str, x["laws"]))] += 1
        changed = [x for x in rows if change(x)]
        same = [x for x in rows if not change(x)]
        deviations = [x for x in rows if x["laws"] != [0, 1 if x["mid"] <= 1 else 3]]
        result[m] = dict(
            paired={k: count(x["delta"][k] for x in rows) for k in rows[0]["delta"]},
            primary={k: count(x["primary_" + k] for x in rows) for k in PRIMARY},
            effects=effects,
            plans=plans,
            changed=count(x["delta"]["stay"] for x in changed),
            deviations=count(x["delta"]["single"] for x in deviations),
            missed=sum(max(x["options"]) > 0 for x in same),
            available=sum(max(x["options"]) > 0 for x in rows),
            stages={
                k: [count(x["stages"][k][i] for x in rows) for i in range(5)]
                for k in PRIMARY
            },
        )
    return result


def audit_again(verify=True):
    hashes = {}
    if verify:
        for job in load(B / "remote.json").values():
            for t, k, h in job:
                assert (t, k) not in hashes
                hashes[t, k] = h
        assert len(hashes) == 60
    study = {}
    for side, label in enumerate(["native", "mirror"]):
        domains = defaultdict(list)
        sets = defaultdict(list)
        groups = defaultdict(list)
        examples = {}
        for t, n in SIZES.items():
            if side and t == "bbob":
                continue
            for b in range(2):
                cells = load(B / f"{t}{b}.json")
                assert set(cells) == {
                    f"{b}_{j}_{m}"
                    for j in (0, 1)
                    for m in range(1 if t == "bbob" else 2)
                }
                for off in range(2):
                    k = f"{b}_{off}_{side}"
                    data = cells[k]
                    if verify:
                        assert hashes.pop((t, k)) == fingerprint(data), (t, k)
                    assert [(r["i"], r["j"]) for r in data] == [
                        (i, j) for i in range(n) for j in range(4)
                    ]
                    for row in data:
                        for m in ("main", "bare"):
                            check_again(row[m], m == "bare")
                        groups[t, b, row["i"]].append(row)
                        r = row["main"]
                        for kind, valid in [
                            ("cost", r["delta"]["stay"] < 0),
                            ("profit", r["delta"]["stay"] > 0),
                            ("miss", not change(r) and max(r["options"]) > 0),
                            (
                                "lost",
                                r["delta"]["single"] < 0 and r["primary_single"] > 0,
                            ),
                            (
                                "saved",
                                r["delta"]["single"] > 0 and r["primary_single"] < 0,
                            ),
                        ]:
                            if valid:
                                examples.setdefault(
                                    kind + "_" + t, [t, k, row["i"], row["j"]]
                                )
                    domains[t].extend(data)
                    sets[k].extend(data)
        assert all(len(g) == 8 for g in groups.values())
        allrows = [x for a in domains.values() for x in a]
        total = stats(allrows)
        by = {t: stats(a) for t, a in domains.items()}
        robust = {}
        for k, v in total["main"]["paired"].items():
            single = {t: r["main"]["paired"][k] for t, r in by.items()}
            robust[k] = dict(
                omit={t: [x - y for x, y in zip(v, w)] for t, w in single.items()},
                macro_pp=round(
                    100 * sum(net(w) / sum(w) for w in single.values()) / len(by), 6
                ),
                groups=count(
                    (z > 0) - (z < 0)
                    for z in [
                        sum(x["main"]["delta"][k] for x in g) for g in groups.values()
                    ]
                ),
            )
        study[label] = dict(
            all=total,
            domains=by,
            blocks={k: stats(a) for k, a in sets.items()},
            robust=robust,
            examples=examples,
        )
    assert not hashes
    a, b = study["native"], study["mirror"]
    tests = {}
    for k in PRIMARY:
        v = a["robust"][k]
        tests[k] = dict(
            blocks=all(net(z["main"]["paired"][k]) > 0 for z in a["blocks"].values()),
            mirror=net(b["all"]["main"]["paired"][k]) > 0,
            withdraw=net(a["all"]["bare"]["paired"][k]) > 0,
            omit=all(net(w) > 0 for w in v["omit"].values()),
            macro=v["macro_pp"] > 0,
            sustained=all(net(w) > 0 for w in a["all"]["main"]["stages"][k]),
        )
    better = all(net(z["all"]["main"]["paired"]["primary"]) > 0 for z in (a, b))
    sustained = all(all(v.values()) for v in tests.values())
    domains = all(
        net(t["main"]["paired"][k]) >= 0 for t in a["domains"].values() for k in PRIMARY
    )
    baselines = all(
        net(t["main"]["paired"][k]) > 0
        for t in a["blocks"].values()
        for k in ["stable", "local", "retry", "predict", "simple"]
    )
    return dict(
        **study,
        tests=tests,
        better=better,
        sustained=sustained,
        domains=domains,
        baselines=baselines,
        solver=better and sustained and domains and baselines,
    )


if __name__ == "__main__":
    result = audit_again()
    p = ROOT / "retest42.json"
    if not p.exists():
        p.write_text(json.dumps(result, indent=1) + "\n", encoding="utf8")
    assert load(p) == result
    print(result["tests"], result["better"], result["solver"])
