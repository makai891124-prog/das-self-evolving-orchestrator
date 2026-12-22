"""Post-hoc domain controls. Never feed these results into the four frozen checkpoints."""

from .review40 import *
from collections import defaultdict
from itertools import product


def stratify(flip):
    strata = defaultdict(list)
    outcomes = []
    wide = []
    merged = set()
    counts = Counter()
    for t, b in product(SIZES, (0, 1)):
        if flip and t == "bbob":
            continue
        for k, rows in load(HERE / f"{t}{b}.json").items():
            if int(k[-1]) != flip:
                continue
            for r in rows:
                a = r["next"]
                counts["gain_rank_disagreement"] += int(a.get("gain") != a.get("rank"))
                if a.get("wide"):
                    wide.append([t, k, r["i"], r["j"]])
                    merged.add((t, b, r["i"], r["j"]))
                x = r["delta"]
                if t == "bbob":
                    assert r["pick"] == 1 and x["c1"] == 0
                else:
                    assert x["c4"] == x["c5"]
                q = dict(
                    simple=x["c1" if t == "bbob" else "c0"],
                    direct=x["local" if t == "bbob" else "c0"],
                    local=x["local"],
                    retry=x["retry"],
                )
                strata[t, r["i"]].append(q)
                outcomes.append(q)
    summary = {k: count(v[k] for v in outcomes) for k in outcomes[0]}
    families = {
        k: count(sign(sum(x[k] for x in group)) for group in strata.values())
        for k in outcomes[0]
    }
    return dict(
        pairs=summary,
        families=families,
        wide=wide,
        distinct_wide=len(merged),
        checks=counts,
    )


if __name__ == "__main__":
    d = {k: stratify(i) for i, k in enumerate(("native", "mirror"))}
    p = ROOT / "split40.json"
    if not p.exists():
        p.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert load(p) == d
    print(d)
