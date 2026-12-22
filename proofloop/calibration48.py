"""v48 prospective audit, stdlib only. Run python -B -m proofloop.calibration48.

Population fixed before scoring: main, original encoding, start 0, both batches,
reached late forks only. Each target occurs once. The three separate binary
forecasts concern LF versus FF: material change, win and loss, including ties in
every denominator. No post-test fitting. Laplace smoothing for leaves and the
pooled training rate. A smaller mean Brier loss is better.

Within each (domain, batch, prior group i) keep the number of events fixed and
permute outcomes over the reached targets. Under conditional exchangeability
each placement is equally likely. For a two-leaf forecast, reducing the Brier
sum is equivalent to increasing the count of events assigned to the high leaf.
Enumerate the exact inclusive upper tail and apply Holm at familywise 0.05 to
all three tests, even for constant strata. To pass, each forecast must also
beat the frozen training rate. The latter is a descriptive hurdle, not another
significance test. No independence of the three labels is assumed.

Repeated starts, reversed encodings, tool ablations, leave-one-domain-out,
per-batch numbers and FL outcomes are descriptive only. Reaching the fork is
selected by the prior policy. Exchangeability need not hold. These tests do
not establish a causal gain from acting or estimate the value of all routes.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).parent / "effect48"
TAGS = (
    "bits bbob cuts iris regression wmodel star bicluster coverage packing "
    "communities maxflow assignment"
).split()
EVENTS = {"material": 0, "gain": 1, "loss": -1}
HEADS = "2a0f2f96d693f63f4ed252723ebe67bfc3d65215ce4459537af6901194bfdeb9"


def read(name):
    return json.loads((ROOT / (name + ".json")).read_text(encoding="utf8"))


def models():
    stages = read("weights")
    heads = stages[-1]["heads"]
    msg = json.dumps(heads, sort_keys=True, separators=(",", ":")).encode()
    assert sha256(msg).hexdigest() == HEADS and set(heads) == set(EVENTS)
    result = {}
    for label, item in heads.items():
        assert item["name"].endswith(f".4.2.{EVENTS[label]}")
        model = item["model"]
        (op, j, k), cut, lo, hi = model["split"]
        assert op == "id" and j == k and (lo, hi) == (0, 1)
        freq = model["freq"]
        n = sum(t for a, t in freq)
        assert n == sum(s["n"] for s in stages) == 950
        baseline = F(1 + sum(a for a, t in freq), n + 2)
        p = [F(a + 1, t + 2) for a, t in freq]
        assert p[0] != p[1]
        result[label] = j, cut, p, baseline
    return result


def collect():
    data = defaultdict(list)
    for tag in TAGS:
        for b in "01":
            table = read(tag + b)
            assert set(table) == {
                f"{b}_{o}_{m}" for o in "01" for m in ("0" if tag == "bbob" else "01")
            }
            for key, group in table.items():
                _, off, flip = key.split("_")
                assert len(group) == 16
                for idx, row in enumerate(group):
                    i, j = divmod(idx, 4)
                    assert (row["i"], row["j"]) == (i, j)
                    for arm in ("main", "cut", "bare"):
                        rec = row[arm]
                        s = rec["s"]
                        assert type(rec["reached"]) is bool and len(s) in (0, 322)
                        if not rec["reached"]:
                            continue
                        assert s
                        rel = rec["rel"]
                        assert len(rel) == 6 and all(len(x) == 6 for x in rel)
                        assert all(
                            a in (-1, 0, 1) and a == -rel[y][x]
                            for x, line in enumerate(rel)
                            for y, a in enumerate(line)
                        )
                        assert min(rel[5][2], rel[5][4]) <= 0
                        data[arm, off, flip].append(
                            ((tag, b, i), s, rel[4][2], rel[5][2])
                        )
    return data


def observations(rows, label, model):
    j, cut, p, rate = model
    event = EVENTS[label]
    return [
        (group, p[int(s[j] > cut)], int(y == event if event else y != 0))
        for group, s, y, _ in rows
    ]


def score(rows, base):
    n = len(rows)
    if not n:
        return {"n": 0, "improvement": None}
    counts = Counter((p, y) for _, p, y in rows)
    loss = sum(t * (p - y) ** 2 for (p, y), t in counts.items()) / n
    null = sum(t * (base - y) ** 2 for (p, y), t in counts.items()) / n
    cells = []
    for p in sorted({p for p, y in counts}):
        yes = counts[p, 1]
        size = yes + counts[p, 0]
        cells.append(dict(p=float(p), events=yes, n=size, observed=yes / size))
    return dict(
        n=n,
        events=sum(y for g, p, y in rows),
        prediction_bins=cells,
        correct_at_half=sum((p > F(1, 2)) == y for _, p, y in rows),
        mean_abs_bin_gap=sum(abs(c["events"] - c["p"] * c["n"]) for c in cells) / n,
        training_rate=float(base),
        brier=float(loss),
        baseline=float(null),
        improvement=float(null - loss),
    )


def exact(rows, probs):
    lo, hi = sorted(probs)
    blocks = defaultdict(list)
    for g, p, y in rows:
        assert p in probs
        blocks[g].append((p, y))
    dist = {0: 1}
    observed = variable = mobile = 0
    for block in blocks.values():
        n = len(block)
        assert 1 <= n <= 4
        h = sum(p == hi for p, y in block)
        m = sum(y for p, y in block)
        k = sum(y for p, y in block if p == hi)
        ways = {
            t: comb(h, t) * comb(n - h, m - t)
            for t in range(max(0, m + h - n), min(m, h) + 1)
        }
        assert sum(ways.values()) == comb(n, m) and k in ways
        observed += k
        if len(ways) > 1:
            variable += 1
            mobile += n
        merged = Counter()
        for a, u in dist.items():
            for b, v in ways.items():
                merged[a + b] += u * v
        dist = merged
    total = sum(dist.values())
    assert observed in dist
    mean = F(sum(i * w for i, w in dist.items()), total)
    tail = F(sum(w for i, w in dist.items() if i >= observed), total)
    delta = 2 * (hi - lo) * (observed - mean) / len(rows) if rows else None
    return tail, dict(
        strata=len(blocks),
        variable_strata=variable,
        variable_rows=mobile,
        assignments=total,
        high_leaf_events=observed,
        expected_high=float(mean),
        improvement_vs_shuffle=None if delta is None else float(delta),
        p_exact=str(tail),
        p=float(tail),
    )


def holm(raw):
    floor = F(0)
    adj = {}
    for i, k in enumerate(sorted(raw, key=raw.get)):
        floor = max(floor, min(F(1), (len(raw) - i) * raw[k]))
        adj[k] = floor
    return adj


def run():
    heads = models()
    data = collect()
    raw = {}
    primary = {}
    sensitivity = {}
    main = data["main", "0", "0"]
    for k, model in heads.items():
        base = model[-1]
        x = observations(main, k, model)
        raw[k], test = exact(x, model[2])
        summary = score(x, base)
        by_batch = [score([r for r in x if r[0][1] == b], base) for b in "01"]
        omitted = {
            t: score([r for r in x if r[0][0] != t], base)["improvement"] for t in TAGS
        }
        primary[k] = dict(**summary, **test, batches=by_batch, drop_domain=omitted)
        sensitivity[k] = {
            "_".join(index): score(observations(rows, k, model), base)
            for index, rows in data.items()
            if index != ("main", "0", "0")
        }
    for k, p in holm(raw).items():
        s = primary[k]
        s.update(
            holm=float(p),
            pass_both=bool(p <= F(1, 20) and s["n"] and s["improvement"] > 0),
        )
    return dict(
        heads=HEADS,
        eligible=len(main),
        total=416,
        primary=primary,
        FL_vs_FF_WLT=[sum(y == i for g, s, z, y in main) for i in (1, -1, 0)],
        descriptive_arm_start_mirror=sensitivity,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(run(), sort_keys=True))
