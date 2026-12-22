"""Objective audit. Compares one paid outcome with every reference on identical targets."""

from .construct50 import blind as f
from collections import Counter
from pathlib import Path
from itertools import chain
import sys

ROOT = f.HERE.parent
TAGS = list(f.panel.SIZES)


def load(home):
    for t in TAGS:
        for batch in (0, 1):
            obj = f.read(home / f"{t}{batch}.json")
            for key, rows in obj.items():
                for rec in rows:
                    yield rec


def result(z):
    y, a, x, p = z["y"], z["a"], z["x"], z["pick"]
    assert len(y) == 20 and len(a) == 16 and len(x) == 42
    assert a == f.alias(a)
    assert z["calls"] == len(set(a)) and z["novel"] == (a[3] not in a[8:])
    assert (
        z["changed"] == (a[3] != a[2])
        and a[0] == a[8 + int(x[11] <= 0)]
        and a[4] == a[8]
    )
    assert z["old"] or a[1] == a[2]
    assert all(y[i] == y[a.index(q)] for i, q in enumerate(a))
    chosen = p["router"]
    assert all(0 <= q < 8 for q in p.values())
    outcome = y[chosen]
    names = ("v49", "reserve", "pre", "post", "read", "anchor", "priority", "shift")
    refs = dict(zip(names, y[:8]))
    refs.update(zip(("v48", "stump", "local", "retry"), y[16:]))
    refs.update({name: y[j] for name, j in p.items() if name != "router"})
    old = min(y[8:16])
    freeze = old if y[2] > old else y[2]
    new = y[3] < freeze
    routed = chosen == 3
    d = dict(
        vs={k: q - outcome for k, q in refs.items()},
        action=chosen,
        novel=z["novel"],
        moved=a[chosen] != a[0],
        change=z["changed"],
        new=new,
        extra=y[3] < old,
        rescued=new and outcome <= y[3],
        lost=new and outcome > y[3],
        paid=routed,
        worse=outcome > y[0],
        miss=outcome > min(y[:5]),
        better=outcome < y[0],
        improved=z["improved"],
        old=z["old"],
        calls=z["calls"],
        start=z["start"],
        idx=z["id"],
        value=y[2] - y[3],
        rebase=y[2] - y[5],
        rerank=y[2] - y[6],
        specificity=y[7] - y[3],
        beyond=y[5] - y[3],
        against=y[0] - y[3],
        routevalue=(y[2] - y[3]) if routed else 0,
    )
    return d


def record(xs):
    xs = list(xs)
    return [sum(z > 0 for z in xs), sum(z == 0 for z in xs), sum(z < 0 for z in xs)]


def detail(rows):
    data = {
        k: sum(z[k] for z in rows)
        for k in "novel moved change new extra rescued lost paid worse miss better improved old calls".split()
    }
    data.update(
        n=len(rows),
        vs={k: record(z["vs"][k] for z in rows) for k in rows[0]["vs"]},
        picks=[sum(z["action"] == i for z in rows) for i in range(8)],
    )
    for k in "value rebase rerank specificity beyond against routevalue".split():
        data[k] = record(z[k] for z in rows)
    return data


def stress(rows):
    s = detail(rows)
    s["domains"] = {
        t: detail([z for z in rows if z["idx"][1] == t])
        for t in TAGS
        if any(z["idx"][1] == t for z in rows)
    }
    s["batch"] = [detail([z for z in rows if z["idx"][0] == batch]) for batch in (0, 1)]
    s["by_probe"] = [detail([z for z in rows if z["improved"] == i]) for i in (0, 1)]
    drops = {}
    for k in s["vs"]:
        scores = {t: d["vs"][k][0] - d["vs"][k][-1] for t, d in s["domains"].items()}
        top = sorted(scores, key=lambda t: -scores[t])[:2]
        drops[k] = dict(
            top=top,
            remaining=sum(q for t, q in scores.items() if t not in top),
            worst=min(scores, key=scores.get),
            domains=record(scores.values()),
        )
    s["withdraw"] = drops
    s["failures"] = {
        k: next((r["idx"] for r in rows if r[k]), None)
        for k in ("new", "rescued", "lost", "worse", "better")
    }
    return s


def summary(home):
    records = list(load(home))
    out = {}
    accepted = True
    for flip, name in enumerate(["native", "mirror"]):
        data = [r for r in records if int(r["main"]["id"][2][-1]) == flip]
        assert len(data) == (4 if home == f.HERE else 3) * 16 * (15 - flip)
        arms = [[result(r[a]) for r in data] for a in f.b.ARMS]
        out[name] = {a: stress(group) for a, group in zip(f.b.ARMS, arms)}
        for k in ("new", "rescued", "better", "worse", "extra"):
            out[name][k + "_intersection"] = [
                sum(v[k] and u[k] for v, u in zip(*arms[j : j + 2])) for j in range(2)
            ]
        out[name]["front"] = [record(r["front"][j] for r in data) for j in range(2)]
        if not flip:
            for arm in f.b.ARMS:
                sec = out[name][arm]
                for k in ("v49", "stump", "local", "retry", "simple", "fixed", "deny"):
                    accepted &= all(
                        t["vs"][k][0] > t["vs"][k][-1] for t in sec["batch"]
                    )
                    accepted &= sec["withdraw"][k]["remaining"] > 0
    out["pass"] = accepted
    return out


def check(home):
    stamps = {}
    for tag in TAGS:
        for i in range(2):
            table = f.read(home / f"{tag}{i}.json")
            for key, rows in table.items():
                for j, rec in enumerate(rows):
                    for k, arm in enumerate(f.b.ARMS):
                        z = rec[arm]
                        assert z["id"] == [i, tag, key, j // 4, j % 4, k]
                stamps[(tag, key)] = f.digest(rows)
    remote = list(chain.from_iterable(f.read(home / "remote.json").values()))
    assert len(stamps) == len(remote) == 116
    assert stamps == {(t, key): h for t, key, h in remote}


def show(home, summary):
    for mode in ("native", "mirror"):
        for arm in f.b.ARMS:
            d = summary[mode][arm]
            print(
                mode,
                arm,
                {k: d[k] for k in ("n", "picks", "new", "rescued", "value", "beyond")},
                d["vs"]["v49"],
                d["withdraw"]["v49"]["remaining"],
            )
    print("promotion", summary["pass"])


if __name__ == "__main__":
    for name in sys.argv[1:] or ["construct50", "option50"]:
        home = ROOT / name
        s = summary(home)
        show(home, s)
        if (home / "remote.json").exists():
            check(home)
        f.put(home / "results.json", s)
