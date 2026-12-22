"""Three possible schedules for a single extra read. Compare disclosure, pooling and cancellation."""

from .catalog42 import ROOT, normalized, bundles, setup40, charts, atoms, ids, catalogs
from .exchange import feasible41
from functools import lru_cache
from collections import Counter
from itertools import product
import json


def mask(slots):
    return sum(1 << t for t in slots)


def plan(path):
    return [ids(C) for C in path]


def fixed(x, levels):
    """No forecast, one path common to all grants. Initial pair is permanent."""
    tiers = [[m for m in levels[k] if not x & ~m] for k in (3, 4, 5)]
    counts = Counter()
    sample = None
    for t, m, e in product(*tiers):
        early = (t & ~m).bit_count()
        late = (m & ~e).bit_count()
        size = (t | m | e).bit_count()
        counts[f"{early}_{late}_{size}"] += 1
        key = (size, early + late, early, t, m, e)
        if sample is None or key < sample:
            sample = key
    return dict(
        tier_sizes=[len(y) for y in tiers],
        counts=dict(counts),
        support=sample[0] if sample else None,
        witness=plan(sample[-3:]) if sample else [],
    )


def strategies(rows):
    """Each strategy specifies one catalogue path in each of the E, M, L schedules."""
    counts = {
        key: Counter()
        for key in ["advance", "now", "one_bit", "before_four", "after", "none"]
    }
    minimum = None
    for E, M, L in product(*rows):
        size = (E[-1] | M[-1] | L[-1]).bit_count()
        predicates = dict(
            advance=True,
            now=M[0] == L[0],
            one_bit=len({E, M, L}) <= 2,
            before_four=E[0] == M[0] == L[0],
            after=E[0] == M[0] == L[0] and M[1] == L[1],
            none=E == M == L,
        )
        for flag, value in predicates.items():
            if value:
                counts[flag][str(size)] += 1
        if predicates["now"]:
            key = (size, E, M, L)
            if minimum is None or key < minimum:
                minimum = key
    return dict(
        hist={k: dict(v) for k, v in counts.items()},
        witness=[plan(v) for v in minimum[1:]] if minimum else [],
    )


def analyze(F, data, record):
    panels = charts(F, data)
    levels = {int(k): list(map(mask, rows)) for k, rows in record["catalogues"].items()}
    # 4 slots and 1 read were excluded by the v41 lower bound.
    final = catalogs(panels, data, 1, 5, len(F))
    assert set(levels[5]) <= set(final)

    @lru_cache(None)
    def allow_three(m):
        return all(feasible41(panel, m, 3) for panel in panels.values())

    starts = []
    for x in levels[2]:
        paths = [[], [], []]
        for e in final:
            if x & ~e:
                continue
            for first in atoms(e & ~x):
                t = x | first
                for second in atoms(e & ~t):
                    m = t | second
                    path = (t, m, e)
                    # A superset of the initial pair can always answer in four reads.
                    if e in levels[5] and m in levels[4]:
                        paths[0].append(path)
                    if e in levels[5] and t in levels[3] and allow_three(m):
                        paths[1].append(path)
                    if t in levels[3] and m in levels[4]:
                        paths[2].append(path)
        candidate = fixed(x, levels)
        result = strategies(paths)
        if any(paths):
            print(
                ids(x),
                list(map(len, paths)),
                candidate["support"],
                result["hist"]["now"],
                flush=True,
            )
        starts.append(
            dict(
                initial=ids(x),
                fixed=candidate,
                paths=[[plan(p) for p in sorted(row)] for row in paths],
                policies=result,
            )
        )
    return dict(one_read=[ids(x) for x in final], starts=starts)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    archives = json.loads((ROOT / "catalog42.json").read_bytes())
    receipt = {}
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        receipt[str(name)] = analyze(F, data, archives[str(name)])
    path = ROOT / "notice43.json"
    if path.exists():
        assert receipt == json.loads(path.read_bytes())
    else:
        path.write_text(json.dumps(receipt, indent=1) + "\n", encoding="utf8")
