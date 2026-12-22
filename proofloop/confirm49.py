"""Classify independently paid outcomes from the third freeze."""

from .recall44 import archived as archived
from .reopen49 import blind as t
from collections import Counter
from functools import lru_cache

b = t.b
r = t.r
f = r.f


@lru_cache(None)
def policy():
    return b.read(t.ROOT / "models.json")[-1]


def score(z):
    f.verify(z)
    obj = policy()
    models = obj["models"]
    feat = t.features(z)
    ids = {k: t.act(p, feat) for k, p in models.items()}
    assert [ids[k] for k in t.LIVE] == z["actual"]
    assert ids["combined"] == ids["prior"] == ids["fresh"] == int(z["x"][11] <= 0)
    i = ids["combined"]
    y = z["scores"]
    m = z["moves"]
    old = b.label(b.policy(), z["x"])
    p, e, drop, able = r.reconstruct(z, r.policies()["active"])
    ids.update(
        read=0,
        first=f.trial(z, old)["index"],
        retained=e["index"],
        reverse=1 - i,
        adversary=obj["attack"]["adversary"],
    )
    ids.update({f"slot{k}": k for k in range(8)})
    vs = {k: f.diff(y[i], y[j]) for k, j in ids.items()}
    vs.update({k: f.diff(y[i], w) for k, w in zip(f.REF, z["reference"])})
    return dict(
        id=z["id"],
        versus=vs,
        prefix=z["prefix"],
        calls=z["calls"],
        chosen=i,
        trigger=i,
        point=int(m[i] != m[0]),
        available=int(m[1] != m[0]),
        decisive=int(y[1] != y[0]),
        right=int(y[i] < y[1 - i]),
        can_beat=int(min(y[:8]) < y[0]),
        best=int(y[i] == min(y[:8])),
        loss_to_reserve=int(min(y[4:8]) < min(y[:4])),
        loss_to_fresh=int(min(y[:4]) < min(y[4:8])),
    )


def group(rows):
    return dict(
        n=len(rows),
        versus={k: f.count(z["versus"][k] for z in rows) for k in rows[0]["versus"]},
        **{
            k: sum(z[k] for z in rows)
            for k in (
                "trigger",
                "point",
                "available",
                "decisive",
                "right",
                "best",
                "can_beat",
                "loss_to_reserve",
                "loss_to_fresh",
            )
        },
        routed=[z["id"] for z in rows if z["versus"]["read"]][:6],
    )


def run():
    rows, g, pr = f.load_tables(t.ROOT, t.panel, t.seal, score, 12)
    r0 = dict(account=f.cost(rows, g, pr, 5), passed=True, incremental=True)
    for flip, label in enumerate(("native", "mirror")):
        r0[label] = {}
        for a, arm in enumerate(b.ARMS):
            data = [z for z in rows if z["id"][-1] == a and int(z["id"][2][-1]) == flip]
            series = [[z for z in data if z["id"][0] == 12 + k] for k in (0, 1)]
            batches = list(map(group, series))
            removed = [
                group([z for z in s if z["id"][1] not in ("maxflow", "star")])
                for s in series
            ]

            def beats(keys):
                return all(
                    f.net(rec["versus"][k]) > 0
                    for rec in batches + removed
                    for k in keys
                )

            ok = beats(("read", "v48", "first", "retained", "stump", "local", "retry"))
            more = beats(("prior", "fresh"))
            r0[label][arm] = dict(
                total=group(data),
                batches=batches,
                removed=removed,
                ok=ok,
                incremental=more,
            )
            r0["passed"] &= ok
            r0["incremental"] &= more
    return r0


if __name__ == "__main__":
    result = run()
    b.put(f.ROOT / "reopen49.json", result)
    print(
        "TEST49",
        result["passed"],
        result["incremental"],
        result["native"]["main"]["total"],
    )
