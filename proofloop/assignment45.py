"""Post-hoc refutation: preserve the observed schedule histogram, break its assignment."""

from . import review45 as a, retest45 as b
from collections import defaultdict, Counter
from fractions import Fraction
import json
from itertools import groupby


def profile(rs, head, clock):
    groups = defaultdict(list)
    for tag, key, x in rs:
        if min(x["r"]) >= 0:
            continue
        i = x["codes"][head]
        start = next((j for j, m in enumerate(a.ALL[i]) if m), 5)
        block = (tag, key, x["law"], start if clock else -1)
        groups[block].append((i, int(x["win"], 16), int(x["loss"], 16)))
    observed = Counter()
    baseline = Counter()
    variable = 0
    changed = 0
    for xs in groups.values():
        hist = Counter(i for i, w, l in xs)
        if len(hist) > 1:
            variable += len(xs)
        for i, w, l in xs:
            ys = set()
            for j, n in hist.items():
                y = a.value(w, l, j)
                ys.add(y)
                rec = dict(
                    win=int(y > 0),
                    loss=int(y < 0),
                    net=y,
                    needed=int(y > 0 and not w & a.MONO),
                )
                if i == j:
                    observed.update(rec)
                baseline.update({k: Fraction(v * n, len(xs)) for k, v in rec.items()})
            if len(ys) > 1:
                changed += 1
    return dict(
        strata=len(groups),
        varying=variable,
        can_change=changed,
        observed=dict(observed),
        expected={k: str(f) for k, f in baseline.items()},
        difference={k: round(float(observed[k] - f), 4) for k, f in baseline.items()},
    )


def run():
    result = {}
    for study, engine, heads in [
        ("v45", a, ["full"]),
        ("v45b", b, ["joint", "rare", "seek", "prior"]),
    ]:
        table = engine.unpack()[0]
        result[study] = {}
        for arm in ("main", "bare") if study == "v45" else ("main", "cut", "bare"):
            for mode in "01":
                rs = [
                    (t, k, x[arm])
                    for (t, k), rows in table.items()
                    if k[-1] == mode
                    for x in rows
                ]
                result[study][arm + mode] = {
                    head: [profile(rs, head, f) for f in (False, True)]
                    for head in heads
                }
    return result


if __name__ == "__main__":
    r = run()
    p = a.ROOT / "assignment45.json"
    if not p.exists():
        p.write_bytes((json.dumps(r, indent=1, sort_keys=True) + "\n").encode())
    assert r == a.load(p)
    print("ASSIGN45", r["v45b"]["main0"]["rare"])
