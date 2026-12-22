"""Read immutable results, test availability and value using paired outcomes."""

from .future49 import blind as lab
from .future49.tree import ARMS, read, digest, Path, json, itertools
from collections import Counter

ROOT = Path(__file__).parent
Q = ROOT / "future49"
TAGS = tuple(lab.panel.SIZES)
REF = lab.REFERENCES
FRAMES = ("main", "cut", "bare")
CHECK = ("zero", "one", "reverse", "undo", "always", "read", *REF)


def count(d):
    c = Counter(d)
    return [c[1], c[-1], c[0]]


def net(c):
    return c[0] - c[1]


def diff(a, b):
    return int(a < b) - int(a > b)


def verify(z):
    assert len(z["scores"]) == len(z["moves"]) == 128
    assert (
        len(z["reference"]) == 4
        and len(z["x"]) == 94
        and len(z["order"]) == len(z["obs"]) == 16
    )
    assert 0 < z["prefix"] <= 36 and all(len(r) == 7 for r in z["obs"])
    points = set(z["moves"])
    same = {}
    for j, (a, b) in enumerate(z["order"]):
        points.update((a, b))
        assert a != b and z["order"][4 * (j // 4)][0] == a
        key = (a, b)
        seq = tuple(z["moves"][j * 8 : j * 8 + 8])
        assert a not in seq and b not in seq
        same.setdefault(key, (seq, z["obs"][j]))
        assert same[key] == (seq, z["obs"][j])
        for k in range(4):
            alt = z["order"][4 * (j // 4) + k][1]
            assert seq[k + 4] == (seq[0] if alt == b else alt)
        for k, t in enumerate(seq):
            val = z["scores"][8 * j + k]
            assert same.setdefault((a, b, t), val) == val
    assert points == set(range(z["calls"]))
    ranks = set(z["scores"] + z["reference"])
    assert ranks == set(range(len(ranks)))


def trial(z, plan):
    ab, s, l, r = plan
    a = ab * 8 + l
    b = ab * 8 + r
    bit = lab.bits(tuple(z["obs"][ab]))[s]
    q = z["scores"]
    chosen = b if bit else a
    return dict(
        index=chosen,
        zero=a,
        one=b,
        reverse=a if bit else b,
        possible=z["moves"][a] != z["moves"][b],
        effective=q[a] != q[b],
        bit=bit,
    )


def qualify(z, plan):
    tests = [
        trial(z, p)
        for p in (plan, lab.ablate(plan, 0), lab.ablate(plan, 1), lab.ablate(plan, 2))
    ]
    ids = {k: tests[0][k] for k in ("zero", "one", "reverse")}
    ids.update(
        zip(("undo", "undo_probe", "undo_both"), [t["index"] for t in tests[1:]])
    )
    return tests, ids


def evaluate(z, plan, policies, others, expected):
    verify(z)
    tests, idx = qualify(z, plan)
    a = tests[0]
    before = tests[1]
    ids = {name: trial(z, p)["index"] for name, p in policies.items()}
    ids.update(idx, read=0, **others)
    assert z["actual"] == [a["index"]] + [ids[t] for t in expected]
    y = z["scores"]
    ref = y[a["index"]]
    scores = {k: diff(ref, y[i]) for k, i in ids.items()}
    scores.update({k: diff(ref, o) for k, o in zip(REF, z["reference"])})
    jp = plan[0]
    reach = sum(len(set(y[8 * j : 8 * j + 8])) > 1 for j in range(16))
    opportunities = [len(set(y[8 * j : 8 * j + 8])) > 1 for j in range(16)]
    physical = [len(set(z["moves"][8 * j : 8 * j + 8])) for j in range(16)]
    return dict(
        id=z["id"],
        chosen=plan,
        event=a,
        versus=scores,
        pair=[t["effective"] for t in tests],
        can=[t["possible"] for t in tests],
        bought=z["order"][jp],
        prefix=z["prefix"],
        calls=z["calls"],
        useful=opportunities[jp],
        old_useful=opportunities[jp % 4],
        front_size=physical[jp],
        oracle=int(min(y) < ref),
        reachable=reach,
        terminal=[diff(y[a["index"]], y[8 * jp + i]) for i in range(8)],
    )


def first(z):
    model = lab.policy()
    p = model["models"]
    chosen = lab.label(model, z["x"])
    compared = dict(
        **p,
        always=p["project"],
        fixed=model["fixed"],
        null=model["old"]["robust"],
        many=model["old"]["many"],
    )
    return evaluate(z, chosen, compared, {}, ["always"])


def load_tables(home, panel, freeze, score, wave):
    assert freeze() == read(home / "seal.json")
    receipts = read(home / "remote.json")
    recorded = {(t, k): h for g in receipts.values() for t, k, h in g}
    assert sum(map(len, receipts.values())) == len(recorded) == 108
    data = []
    grouped = 0
    prefixes = 0
    for t, b in itertools.product(TAGS, range(2)):
        doc = read(home / f"{t}{b}.json")
        assert set(doc) == {
            f"{b}_{u}_{m}" for u in range(2) for m in range(1 + (t != "bbob"))
        }
        for k, records in doc.items():
            assert digest(records) == recorded.pop((t, k))
            assert len(records) == 4 * panel.SIZES[t]
            grouped += len(records) // 4
            for h, item in enumerate(records):
                assert item["cut"]["prefix"] == item["bare"]["prefix"]
                prefixes += item["main"]["prefix"] + item["cut"]["prefix"]
                for a, tag in enumerate(ARMS):
                    z = item[tag]
                    assert z["id"] == [wave + b, t, k, h // 4, h % 4, a]
                    data.append(score(z))
    assert not recorded
    return data, grouped, prefixes


def transitions(rows, name):
    def test(z):
        if name == "whole":
            return z["old_useful"], z["useful"]
        return z[name][1], z[name][0]

    return {
        label: sum(test(z) == key for z in rows)
        for label, key in zip(
            ("absent", "created", "lost", "kept"),
            itertools.product([False, True], repeat=2),
        )
    }


def profile(rows):
    versus = {k: count(z["versus"][k] for z in rows) for k in rows[0]["versus"]}
    kinds = {k: transitions(rows, k) for k in ("can", "pair", "whole")}
    bins = {
        name: count(z["versus"]["undo"] for z in rows if z["pair"][:2] == case)
        for name, case in zip(
            ("none", "lose", "create", "retain"),
            ([False, False], [False, True], [True, False], [True, True]),
        )
    }
    return dict(
        n=len(rows),
        versus=versus,
        intervention=kinds,
        undo=bins,
        effective=sum(z["event"]["effective"] for z in rows),
        proposed=sum(z["event"]["possible"] for z in rows),
        capacity=sum(z["useful"] for z in rows),
        gap=sum(z["oracle"] for z in rows),
        slots=[count(z["terminal"][i] for z in rows) for i in range(8)],
        frequencies=dict(Counter(str(z["chosen"]) for z in rows)),
    )


def aggregate(data, keys=CHECK):
    result = {}
    passed = True
    for m, form in enumerate(("native", "mirror")):
        result[form] = {}
        for i, arm in enumerate(ARMS):
            group = [x for x in data if x["id"][-1] == i and int(x["id"][2][-1]) == m]
            batches = [
                profile([x for x in group if int(x["id"][2][0]) == b]) for b in range(2)
            ]
            ablate = [
                profile(
                    [
                        x
                        for x in group
                        if x["id"][1] not in ("maxflow", "star")
                        and int(x["id"][2][0]) == b
                    ]
                )
                for b in range(2)
            ]
            required = keys if form == "native" else ("read", *REF)
            ok = all(
                net(report["versus"][k]) > 0
                for report in batches + ablate
                for k in required
            )
            result[form][arm] = dict(
                ok=ok, total=profile(group), batches=batches, ablate=ablate
            )
            passed = passed and ok
    result["passed"] = passed
    return result


def cost(rows, prior, prefixes, nlive):
    tail = sum(54 - z["prefix"] for z in rows)
    out = dict(
        prior=prior * 18,
        prefix=prefixes,
        tail=tail * nlive,
        references=tail * 4,
        tree_prefix=tail - 3 * len(rows),
        tree=sum(z["calls"] for z in rows),
    )
    return dict(out, total=sum(out.values()))


def run():
    rows, prior, prefixes = load_tables(Q, lab.panel, lab.seal, first, 8)
    result = aggregate(rows)
    result["account"] = cost(rows, prior, prefixes, 2)
    return result


if __name__ == "__main__":
    r = run()
    lab.put(ROOT / "review49.json", r)
    print("REVIEW49", r["passed"], r["native"]["main"]["total"]["versus"]["v48"])
