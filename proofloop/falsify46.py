"""Post-hoc timing falsification. Never selects or overwrites a deployed action."""

from . import retest46 as b
from collections import defaultdict, Counter
from itertools import combinations
import json


def analyze(rows):
    rs = [(label, x) for label, x in rows if x["root"]]

    # The two timing options were frozen before the follow-up.
    def report(fn):
        cells = defaultdict(list)
        for k, x in rs:
            if b.timing(x):
                cells[fn(x)].append((k, b.timing(x)))
        mismatches = []
        floor = 0
        for key, values in cells.items():
            left = [k for k, v in values if v > 0]
            right = [k for k, v in values if v < 0]
            floor += min(len(left), len(right))
            if left and right:
                mismatches.append(
                    dict(
                        key=list(key) if isinstance(key, tuple) else key,
                        early=left,
                        late=right,
                    )
                )
        return dict(
            cells=len(cells),
            conflicts=len(mismatches),
            min_mistakes=floor,
            pairs=sum(len(c["early"]) * len(c["late"]) for c in mismatches),
            example=mismatches[0] if mismatches else None,
        )

    distinctions = {
        "no_signal": lambda x: 0,
        "selected_bit": lambda x: int(x["root"][39] > 16),
        "score": lambda x: x["root"][39],
        "law_score": lambda x: (x["law"], x["root"][39]),
        "law_shape_score": lambda x: (x["law"], x["root"][39], *x["root"][17:23]),
        "all": lambda x: tuple(x["root"]),
    }
    evidence = {k: report(f) for k, f in distinctions.items()}
    # Distinguish action identity, terminal ties and genuine mistakes.
    same = [x for k, x in rs if x["leaf"][b.EARLY] == x["leaf"][b.LATE]]
    assert all(not b.timing(x) for x in same)
    tied = [x for k, x in rs if not b.timing(x)]
    actual = b.count(x["delta"]["policy_reverse"] for k, x in rs)
    assert actual[1] >= evidence["selected_bit"]["min_mistakes"]
    pairs = []
    for (i, x), (j, y) in combinations([(i, x) for i, x in rs if b.timing(x)], 2):
        if b.timing(x) * b.timing(y) >= 0 or x["root"][39] != y["root"][39]:
            continue
        # Prefer same task family, different source group, same action law, then fewest differences.
        if i[:3] == j[:3]:
            continue
        differing = [h for h, (u, v) in enumerate(zip(x["root"], y["root"])) if u != v]
        pair = dict(
            left=i,
            right=j,
            score=x["root"][39],
            different=differing,
            early=[b.timing(x), b.timing(y)],
            outcomes=[[r["relative"][k] for k in (b.EARLY, b.LATE)] for r in (x, y)],
        )
        pairs.append(
            ((i[0] != j[0], x["law"] != y["law"], i[1] != j[1], len(differing)), pair)
        )
    return dict(
        n=len(rows),
        active=len(rs),
        identical=len(same),
        same_loss_only=len(tied) - len(same),
        decisions=actual,
        alias_zero=sum(x["root"][16] == 1 for _, x in rs),
        genuine_zero=sum(x["root"][16] != 1 and not x["root"][39] for _, x in rs),
        distinctions=evidence,
        nearest=min(pairs, key=lambda z: z[0])[1] if pairs else None,
    )


def run():
    data, _ = b.unpack()
    return {
        a
        + s: analyze(
            [
                ([t, k, x["i"], x["j"]], x[a])
                for (t, k), z in data.items()
                if k[-1] == s
                for x in z
            ]
        )
        for a in b.ARMS
        for s in "01"
    }


if __name__ == "__main__":
    report = run()
    path = b.ROOT / "falsify46.json"
    blob = (json.dumps(report, sort_keys=True, indent=1) + "\n").encode()
    if not path.exists():
        path.write_bytes(blob)
    assert b.load(path) == json.loads(blob)
    print("CONFLICT46", report["main0"]["nearest"])
