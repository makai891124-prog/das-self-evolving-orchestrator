"""A conservative payoff ceiling for any selector of the same two measured single trajectories."""

from pathlib import Path
from itertools import product
import json
from collections import Counter

ROOT = Path(__file__).parent / "refute"


def ceiling(move, pair, paid, rival):
    # Larger objectives are worse. The restarted rival includes its original trial.
    # pair compares B with A, paid compares the selected action with the restarted rival.
    if (1 - 2 * move) * pair < 0:
        return paid  # unchosen option strictly worse
    if move != rival or pair == 0:
        # The alternative is included in the rival, or is tied with its single trial
        # to within the comparison tolerance. Neither can beat its best restart.
        return max(0, paid)
    return 1


def sanity():
    for eps in (0, 1, 2):

        def compare(a, b):
            return int(a < b - eps) - int(b < a - eps)

        for a, b, c, m, r in product(
            range(-4, 5), range(-4, 5), range(-4, 5), range(2), range(2)
        ):
            rival = min((a, b)[r], c)
            best = compare(min(a, b), rival)
            p = compare((a, b)[m], rival)
            assert p <= best <= ceiling(m, compare(b, a), p, r)


def calculate():
    result = {}
    for code in ("0", "1"):
        by = {}
        for t in ["bits", "bbob", "cuts", "digits"]:
            for k, groups in json.loads((ROOT / (t + ".json")).read_bytes()).items():
                if not k.endswith(code):
                    continue
                c = Counter()
                for g in groups:
                    for row in g["outcomes"]:
                        for r, name in enumerate(("archive", "v37")):
                            p = row["paid"][name]
                            bound = ceiling(g["move"], row["pair"], p, r)
                            assert p <= bound <= 1
                            c[name + "_observed"] += p
                            c[name + "_upper"] += bound
                        c["tasks"] += 1
                by[t + "_" + k] = c
        result[code] = dict(
            blocks=by,
            aggregate={
                k: sum(v[k] for v in by.values()) for k in next(iter(by.values()))
            },
        )
    return result


if __name__ == "__main__":
    sanity()
    d = calculate()
    p = ROOT / "ceiling.json"
    if not p.exists():
        p.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert json.loads(p.read_bytes()) == d
    print([v["aggregate"] for v in d.values()])
