"""Use only the recorded physical points, pre-probe ledger and ordinal comparisons."""

from .recall44 import archived as archived
from . import review49 as f
from .retain49 import blind as h
from functools import lru_cache
from itertools import permutations
from collections import Counter

b = h.b
ROOT = f.ROOT


@lru_cache(None)
def policies():
    return b.read(h.HOME / "log.json")[-1]["models"]


def reconstruct(z, code):
    a, k, s = code
    # Check the independent point schedule, only IDs seen by step 52.
    ids = [t[1] for t in z["order"][a * 4 : a * 4 + 4]]
    perm = list(permutations(range(4)))[k]
    xs = list(dict.fromkeys(ids[i] for i in perm))
    p, d, ok = h.define(z, code)
    assert ok == (len(xs) >= 3)
    trial = f.trial(z, p)
    if ok:
        i, j, l = xs[:3]
        assert z["order"][p[0]][1] == i and trial["possible"]
        assert z["order"][d // 8][1] == j
        assert [z["moves"][q] for q in (trial["zero"], trial["one"], d)] == [j, l, l]
        for q in (trial["zero"], trial["one"], d):
            y = z["scores"][q]
            u = 4 * a + ids.index(z["moves"][q])
            v = ids.index(z["order"][q // 8][1])
            assert y == z["scores"][8 * u + 4 + v]
    else:
        assert trial["index"] == trial["zero"] == trial["one"] == d == 32 * a
    return p, trial, d, ok


def score(z):
    models = policies()
    active, t, drop, able = reconstruct(z, models["active"])
    op, ot, od, oa = reconstruct(z, models["open"])
    back, bt, bd, ba = reconstruct(z, [0] + models["open"][1:])
    assert active[0] < 4
    idx = {k: h.define(z, p)[0] for k, p in models.items()}
    first = b.label(b.policy(), z["x"])
    idx["old"] = first
    extra = dict(skip=drop)
    record = f.evaluate(
        z, active, idx, extra, ["zero", "one", "reverse", "skip", "open"]
    )
    y = z["scores"]
    assert t["possible"] == able
    # The family of fixed pairs covers the adaptive outcome pointwise.
    assert y[t["index"]] in (y[t["zero"]], y[t["one"]])
    state = [ot["effective"], bt["effective"]]
    record.update(
        able=able,
        plan=models["active"],
        fired=bool(able and t["bit"]),
        open_pair=state,
        open_can=[oa, ba],
        open_gain=f.diff(y[ot["index"]], y[bt["index"]]),
        open_score=[
            f.diff(y[ot["index"]], y[q])
            for q in (ot["zero"], ot["one"], od, ot["reverse"], 0)
        ],
        clean=int(y[t["index"]] == min(y[q] for q in (t["zero"], t["one"], drop))),
        claim=int(t["effective"] and y[t["index"]] < y[t["reverse"]]),
        no_better=int(able and y[t["index"]] < y[drop]),
    )
    return record


def detail(rows):
    def overlap(field):
        cs = Counter(tuple(x[field]) for x in rows)
        return dict(keep=cs[1, 1], create=cs[1, 0], lost=cs[0, 1], absent=cs[0, 0])

    return dict(
        n=len(rows),
        eligible=sum(x["able"] for x in rows),
        changed=sum(x["fired"] for x in rows),
        correct=sum(x["claim"] for x in rows),
        above_skip=sum(x["no_better"] for x in rows),
        missed=sum(1 - x["clean"] for x in rows),
        open_can=overlap("open_can"),
        open_pair=overlap("open_pair"),
        open_score=[f.count(x["open_score"][i] for x in rows) for i in range(5)],
        open_gain=f.count(x["open_gain"] for x in rows),
        compare={
            k: f.count(x["versus"][k] for x in rows)
            for k in ("zero", "one", "reverse", "skip", "v48", "old", "read")
        },
    )


def run():
    rows, g, pref = f.load_tables(h.HOME, h.panel, h.seal, score, 10)
    keys = ("zero", "one", "reverse", "skip", "old", "read", *f.REF)
    r = f.aggregate(rows, keys)
    r["account"] = f.cost(rows, g, pref, 6)
    r["active"] = policies()["active"]
    r["open"] = policies()["open"]
    for m, form in enumerate(("native", "mirror")):
        for i, arm in enumerate(b.ARMS):
            section = r[form][arm]
            group = [x for x in rows if x["id"][-1] == i and int(x["id"][2][-1]) == m]
            section["additional"] = detail(group)
            section["by_domain"] = {
                t: detail([x for x in group if x["id"][1] == t])
                for t in f.TAGS
                if t != "bbob" or not m
            }
            # "pair" and "whole" compare the unchanged preparation under active.
            # The intervention that changes the first action is reported under open_pair.
    return r


if __name__ == "__main__":
    r = run()
    b.put(ROOT / "retest49.json", r)
    print("RETEST49", r["passed"], r["native"]["main"]["additional"])
