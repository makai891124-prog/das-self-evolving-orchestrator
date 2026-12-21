"""Adversarial audit of the score-only heuristic using reachable thresholds.

An artificial top score keeps the record alive. Each record-high observation
on that path creates a potential switch. The same real objective then scores
both representatives. This intervention never changes the submitted solver.
"""

from .trace_study33 import *
from .trace_replica33 import population
from . import trace_study33 as source


def split(f, prior, group, switched):
    for j, r in enumerate((group[0], group[1], switched)):
        pin = prior[0]
        path, _ = trace(f, r, [pin, float("inf")])
        levels = list(dict.fromkeys(list(accumulate((v for v, x in path), max))[13:17]))
        levels.append(levels[-1] + max(1, abs(levels[-1])))
        trials = [trace(f, r, [pin, v]) for v in levels]
        for k, (lo, hi) in enumerate(zip(levels, levels[1:])):
            b, y = trials[k]
            a, x = trials[k + 1]
            flags = {
                t
                for t, v in enumerate(accumulate((q[0] for q in a), max), 1)
                if lo <= v < hi
            }
            first = next(
                (t for t, (p, q) in enumerate(zip(a, b), 1) if p[1] != q[1]), 0
            )
            if not flags.intersection(range(14, 18)):
                raise ValueError("cut not hit")
            if first and not any(t < first for t in flags):
                raise ValueError("premature split")
            yield dict(
                context=j,
                flags=flags,
                first=first,
                effect=bool(diff(x, y)),
                low=round(float(lo), 9),
                high=round(float(hi), 9),
                low_loss=round(float(y), 9),
                high_loss=round(float(x), 9),
                slot=k,
            )


def tabulate(rows, keys):
    d = Counter()
    witness = None
    for r in rows:
        hit = not r["flags"].isdisjoint(keys)
        changed = r["effect"]
        d.update(
            n=1,
            alerts=int(hit),
            changed=int(changed),
            miss=int(changed and not hit),
            excess=int(hit and not changed),
        )
        if changed and not hit and witness is None:
            witness = dict(r, flags=sorted(r["flags"]))
    return dict(total=d, example=witness)


def test(cache):
    if seal() != read(ROOT / "freeze.json"):
        raise ValueError("drift")
    keys = read(ROOT.parent / "traces33_dev.json")["selected"]
    with override.object(source, "trial", split):
        # Blind to batch B while choosing the new cover.
        a = population(cache, 0)
        baseline = tabulate(a, keys)
        learned = fit(a) if baseline["total"]["miss"] else keys
        report = dict(
            old=baseline, new=tabulate(a, learned), before=keys, after=learned
        )
        put(ROOT.parent / "critical_a33.json", report)
        print("A", keys, learned, baseline, flush=True)
        b = population(cache, 1)
        check = dict(
            old=tabulate(b, keys),
            new=tabulate(b, learned),
            all_slots=tabulate(b, range(14, 18)),
            before=keys,
            after=learned,
        )
        print("B", check, flush=True)
        put(ROOT.parent / "critical_b33.json", check)


if __name__ == "__main__":
    test(Path(sys.argv[1]))
