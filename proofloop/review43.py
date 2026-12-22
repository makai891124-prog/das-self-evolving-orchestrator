"""Independent receipt audit. Pure standard library, no policy evaluation or fitting."""

from .review42 import count, net, fingerprint, load, ROOT
from collections import Counter
from hashlib import sha256
import json

HERE = ROOT / "observe43"
SIZES = dict(
    bits=12,
    bbob=12,
    digits=4,
    cuts=6,
    iris=6,
    independent=6,
    matching=6,
    regression=6,
    medoids=6,
    classifier=6,
)
PRIMARY = ["old", "single", "rank"]


def sign(n):
    return (n > 0) - (n < 0)


def verify(r):
    assert 0 < r["prefix"] <= 36
    n = r["prefix"] + (54 - r["prefix"]) // 2
    m = n + (54 - n) // 2
    assert (n, m, 4 * (m - n) + 16 * (54 - m)) == (r["n"], r["pivot"], r["queries"])
    s = r["score"]
    k = r["plan"]
    d = r["delta"]
    q = r["q"]
    assert len(s) == 16 and sum(s) == 0 and all(-15 <= v <= 15 for v in s)
    assert r["enabled"] in (0, 1) and k == (r["raw"] if r["enabled"] else 5 * q)
    assert r["raw"] == r["stages"][-1] and len(r["stages"]) == 5
    assert len(r["fallback"]) == 16 and all(0 <= f <= 54 - n for f in r["fallback"])
    assert len(r["counts"]) == 4
    for i, c in enumerate(r["counts"]):
        assert 0 <= c["clean"] <= c["options"] <= c["fresh"] <= c["paths"] <= 4
        assert c["paths"] > 0 and len(c["viable"]) == len(c["versus"]) == 4
        assert c["options"] <= sum(c["viable"]) and bool(c["options"]) == any(
            c["viable"]
        )
        assert c["clean"] <= sum(
            z and not r["fallback"][4 * i + j] for j, z in enumerate(c["viable"])
        )
        for j, z in enumerate(c["viable"]):
            if z:
                assert s[i * 4 + j] > s[q * 5]
            assert c["versus"][j] == sign(s[i * 4 + j] - s[q * 4 + j])
        if i == q:
            assert c["immediate"] == 0
    assert r["diagonal"] == [sign(a - s[r["p"] * 5]) for a in s[::5]]
    assert r["timeline"] == [sign(s[a] - s[5 * q]) for a in r["stages"]]
    assert r["ungated"]["old"] == r["timeline"][-1]
    assert d["best"] == sign(s[k] - max(s))
    assert d["same_tail"] == r["counts"][k // 4]["versus"][k % 4]
    idx = dict(
        stay=5 * r["p"], old=5 * q, same_middle=k // 4 * 4 + q, same_tail=q * 4 + k % 4
    )
    idx.update(
        {j: r[j] for j in ("outcome", "future", "raw", "attack", "progress", "removed")}
    )
    for j, a in idx.items():
        assert 0 <= a < 16 and d[j] == sign(s[k] - s[a])
    if k == q * 5:
        assert d["single"] == r["legacy"]
    if k == r["raw"]:
        assert d["single"] == r["ungated"]["single"]
    return True


def extract():
    for name, sha in load(HERE / "seal.json").items():
        assert (
            sha256((ROOT / name).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            == sha
        )
    table = {}
    bodies = {}
    for t, size in SIZES.items():
        for b in (0, 1):
            z = load(HERE / f"{t}{b}.json")
            assert set(z) == {
                f"{b}_{o}_{m}" for o in (0, 1) for m in range(1 + (t != "bbob"))
            }
            for k, v in z.items():
                assert len(v) == 4 * size
                for pos, r in enumerate(v):
                    assert (r["i"], r["j"]) == divmod(pos, 4)
                    for a in ("main", "bare"):
                        verify(r[a])
                table[t, k] = fingerprint(v)
                bodies[t, k] = v
    assert len(table) == 76
    return table, bodies


def audit_block(rows):
    swapped = [r for r in rows if r["plan"] // 4 != r["q"]]

    def at(r, j=-1):
        return r["counts"][
            (
                r["plan"] // 4
                if j < 0
                else r[("q", "outcome", "future", "raw")[j]] // (1 if j == 0 else 4)
            )
        ]

    def shift(r, name, ref=0):
        return sign(at(r)[name] - at(r, ref)[name])

    def changes(sub):
        return {
            t: count(shift(r, t) for r in sub)
            for t in ("paths", "fresh", "options", "clean")
        }

    bigger = [r for r in swapped if shift(r, "options") == 1]
    cand = [r for r in rows if r["enabled"]]
    return dict(
        n=len(rows),
        budget=234 * (len(rows) // 4),
        forks=sum(r["queries"] for r in rows),
        enabled=len(cand),
        actual=sum(r["plan"] != 5 * r["q"] for r in rows),
        paired={k: count(r["delta"][k] for r in rows) for k in rows[0]["delta"]},
        legacy=count(r["legacy"] for r in rows),
        forced={k: count(r["ungated"][k] for r in rows) for k in PRIMARY},
        snapshots=[count(r["timeline"][i] for r in rows) for i in range(5)],
        candidate_attribution={k: count(r["delta"][k] for r in cand) for k in PRIMARY},
        paired_at_gate={
            j: count(sign(r["score"][r["raw"]] - r["score"][r[j]]) for r in cand)
            for j in ("outcome", "attack", "removed", "progress", "future")
        },
        ungated_ablation={
            j: count(sign(r["score"][r["raw"]] - r["score"][r[j]]) for r in rows)
            for j in ("outcome", "attack", "removed", "progress", "future")
        },
        forced_options_vs_old=count(
            sign(at(r, 3)["options"] - at(r, 0)["options"]) for r in rows
        ),
        middle=len(swapped),
        changed=changes(swapped),
        tail_fixed=count(r["delta"]["same_tail"] for r in swapped),
        shared=count(v for r in swapped for v in at(r)["versus"]),
        robust=sum(
            min(at(r)["versus"]) >= 0 and max(at(r)["versus"]) > 0 for r in swapped
        ),
        mixed=sum(min(at(r)["versus"]) < 0 < max(at(r)["versus"]) for r in swapped),
        immediate=count(at(r)["immediate"] for r in swapped),
        more_but_no_extra=sum(
            shift(r, "paths") > 0 and shift(r, "options") <= 0 for r in swapped
        ),
        options_realized=count(r["delta"]["old"] for r in bigger),
        with_clean_increase=count(
            r["delta"]["old"] for r in bigger if shift(r, "clean") > 0
        ),
        added_without_fallback=sum(shift(r, "clean") > 0 for r in bigger),
        changed_only_end=count(
            r["delta"]["old"]
            for r in rows
            if r["plan"] // 4 == r["q"] and r["plan"] % 4 != r["q"]
        ),
        fallback=count(r["delta"]["old"] for r in rows if r["fallback"][r["plan"]]),
        no_fallback=count(
            r["delta"]["old"]
            for r in rows
            if not r["fallback"][r["plan"]] and not r["fallback"][5 * r["q"]]
        ),
        vs_option_training=count(shift(r, "options", 2) for r in rows),
        vs_outcome_training=count(shift(r, "options", 1) for r in rows),
        forced_options=count(-shift(r, "options", 3) for r in rows),
        option_vs_outcome=count(
            sign(at(r, 2)["options"] - at(r, 1)["options"]) for r in rows
        ),
        option_vs_outcome_score=count(
            sign(r["score"][r["future"]] - r["score"][r["outcome"]]) for r in rows
        ),
        potential=sum(
            max(c["options"] for c in r["counts"]) > at(r, 0)["options"] for r in rows
        ),
        hidden_losses=sum(r["ungated"]["old"] == -1 and not r["enabled"] for r in rows),
        hidden_wins=sum(r["ungated"]["old"] == 1 and not r["enabled"] for r in rows),
    )


def evaluate(bodies, m, arm):
    rows = [(t, k, x) for (t, k), v in bodies.items() if k.endswith(m) for x in v]
    domains = sorted(set(t for t, k, x in rows))
    blocks = {
        k: audit_block([x[arm] for t, z, x in rows if k == z])
        for k in sorted(set(k for t, k, x in rows))
    }
    by = {t: audit_block([x[arm] for u, k, x in rows if t == u]) for t in domains}
    more = audit_block([x[arm] for t, k, x in rows if t in ("medoids", "classifier")])
    omit = {
        t: {a: count(x[arm]["delta"][a] for u, k, x in rows if u != t) for a in PRIMARY}
        for t in domains
    }
    steady = all(
        net(b["paired"][a]) > 0
        for b in blocks.values()
        for a in PRIMARY + ["local", "retry"]
    )
    steady &= all(
        net(b["paired"][a]) > 0 for b in list(by.values()) + [more] for a in PRIMARY
    )
    steady &= all(net(b[a]) > 0 for b in omit.values() for a in PRIMARY)
    expansion = all(
        min(
            net(b["changed"]["options"]),
            net(b["changed"]["clean"]),
            net(b["tail_fixed"]),
            net(b["paired"]["outcome"]),
        )
        > 0
        for b in blocks.values()
    )
    examples = {}
    for t, k, x in rows:
        r = x[arm]
        i = r["plan"] // 4
        q = r["q"]
        c = r["counts"][i]
        old = r["counts"][q]
        d = r["delta"]
        if i == q:
            continue
        for title, test in dict(
            extra_but_loss=c["options"] > old["options"] and d["old"] < 0,
            path_inflation=c["paths"] > old["paths"] and c["options"] <= old["options"],
            all_tails=min(c["versus"]) >= 0
            and max(c["versus"]) > 0
            and c["clean"] > old["clean"],
            later_reversal=c["immediate"] < 0 and d["old"] > 0,
            transfer_inverts=x["main"]["delta"]["old"] * x["bare"]["delta"]["old"] < 0,
        ).items():
            if test and title not in examples:
                examples[title] = [t, k, x["i"], x["j"]]
    return dict(
        total=audit_block([x[arm] for t, k, x in rows]),
        blocks=blocks,
        domains=by,
        new=more,
        omit=omit,
        steady=steady,
        expansion=expansion,
        examples=examples,
    )


def review43():
    table, bodies = extract()
    checks = load(HERE / "remote.json")
    stamps = [(t, k, d) for job in checks.values() for t, k, d in job]
    assert (
        len(checks) == 20
        and len(stamps) == 76
        and {(t, k): d for t, k, d in stamps} == table
    )
    result = {}
    for m in ("0", "1"):
        r = {a: evaluate(bodies, m, a) for a in ("main", "bare")}
        q = [x for (t, k), xs in bodies.items() if k.endswith(m) for x in xs]
        r["prefix"] = count(x["prefix_change"] for x in q)
        r["interaction"] = {
            key: dict(
                Counter(
                    str(x["main"]["delta"][key]) + "/" + str(x["bare"]["delta"][key])
                    for x in q
                )
            )
            for key in PRIMARY
        }
        result[("native", "mirror")[int(m)]] = r
    policies = [r[a] for r in result.values() for a in ("main", "bare")]
    result.update(
        stable=all(x["steady"] for x in policies),
        expanded=all(x["expansion"] for x in policies),
    )
    return result


if __name__ == "__main__":
    x = review43()
    p = ROOT / "review43.json"
    if not p.exists():
        p.write_bytes((json.dumps(x, indent=1, sort_keys=True) + "\n").encode())
    assert load(p) == x
    print("76 verified. Stable", x["stable"], "expanded", x["expanded"])
    for k in ["native", "mirror"]:
        for arm in ["main", "bare"]:
            a = x[k][arm]["total"]
            print(
                k,
                arm,
                a["paired"]["old"],
                a["paired"]["single"],
                a["changed"]["options"],
                a["tail_fixed"],
            )
