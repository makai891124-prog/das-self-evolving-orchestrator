"""All optimal shared terminal catalogues for reliable reads and one late loss."""

from .exchange import allowed, atoms, charts, normalized, bundles, setup40, ROOT
from collections import Counter
from functools import lru_cache
import json


def obligation(chart, d):
    world, permanent, hits, partitions = chart

    @lru_cache(None)
    def node(s, depth):
        viable = allowed(s, chart)
        if viable & permanent:
            return True
        splits = []
        if depth:
            for x in sorted({min(s & p, s & ~p) for p in partitions} - {0}):
                a, b = node(x, depth - 1), node(s ^ x, depth - 1)
                if a is True and b is True:
                    return True
                splits.append((a, b))
        return viable, splits

    root = node(world, d)
    node.cache_clear()
    if root is True:
        return

    def ask(chosen, available, left):
        # -1 certifies success. Otherwise every completion hits the result.
        seen = {}

        def step(n):
            if n is True:
                return -1
            if id(n) in seen:
                return seen[id(n)]
            mask, splits = n
            need = 2 - (mask & chosen).bit_count()
            if need <= 0:
                return -1
            extra = mask & available
            result = extra if left >= need and extra.bit_count() >= need else 0
            for a, b in splits:
                x = step(a)
                if x == 0:
                    continue
                y = step(b)
                if y == 0:
                    continue
                if x == y == -1:
                    result = -1
                    break
                if left == 1:
                    result |= x & y
                else:
                    result |= (
                        x
                        if y == -1 or (x != -1 and x.bit_count() <= y.bit_count())
                        else y
                    )
            seen[id(n)] = result
            return result

        return step(root)

    return ask


def catalogs(panels, data, d, k, n):
    rows = []
    for i in sorted(data, key=lambda i: data[i][-1][d].bit_count()):
        f = obligation(panels[i], d)
        if f:
            rows.append(f)
    print("rows", len(rows), flush=True)
    records = []
    costs = Counter()

    def search(chosen, available, left):
        costs[left] += 1
        target = None
        for row in rows:
            r = row(chosen, available, left)
            if r == 0:
                return
            if r == -1:
                continue
            if left == 1:
                available &= r
                target = available
                if not available:
                    return
            elif target is None or r.bit_count() < target.bit_count():
                target = r
        assert target is not None
        if left == 1:
            records.extend(chosen | bit for bit in atoms(target))
        else:
            for bit in atoms(target):
                available ^= bit
                search(chosen | bit, available, left - 1)

    search(0, (1 << n) - 1, k)
    assert len(records) == len(set(records))
    print(d, k, len(records), costs, flush=True)
    return sorted(records)


def ids(x):
    return [v.bit_length() - 1 for v in atoms(x)]


def deadend(x, layers):
    """A starter can fit separately into all sizes without supporting a nested path."""
    candidates = {str(k): [y for y in layers[k] if not x & ~y] for k in [3, 4, 5]}
    if not all(candidates.values()):
        return
    links = [
        [ids(y), ids(z)] for y in candidates["3"] for z in candidates["4"] if not y & ~z
    ]
    if any(
        not z & ~w
        for z in candidates["4"]
        for y in candidates["3"]
        if not y & ~z
        for w in candidates["5"]
    ):
        return
    return dict(
        start=ids(x),
        extensions={k: list(map(ids, ys)) for k, ys in candidates.items()},
        first_links=links,
    )


def network(layers):
    chains = [[x] for x in layers[2]]
    costs = {x: 0 for x in layers[5]}
    suffixes = {x: 1 for x in layers[5]}
    gaps = {}
    for k in (4, 3, 2):
        this, nxt = layers[k], layers[k + 1]
        distance = lambda x, y: (x & ~y).bit_count()
        rows = {}
        for x in this:
            next_options = [y for y in nxt if distance(x, y) == 0]
            rows[x] = dict(
                slots=ids(x),
                minimum_change=min(distance(x, y) for y in nxt),
                total_change=min(distance(x, y) + costs[y] for y in nxt),
                options=len(next_options),
                complete=sum(suffixes[y] for y in next_options),
            )
        costs = {x: r["total_change"] for x, r in rows.items()}
        suffixes = {x: r["complete"] for x, r in rows.items()}
        gaps[str(k)] = list(rows.values())
    for k in (3, 4, 5):
        chains = [path + [y] for path in chains for y in layers[k] if not path[-1] & ~y]
    dead = [p for x in layers[2] if (p := deadend(x, layers))]
    assert len(chains) == sum(suffixes.values())
    return dict(
        catalogues={str(k): list(map(ids, v)) for k, v in layers.items()},
        retention=gaps,
        nested=[[ids(x) for x in p] for p in chains],
        incompatible=dead,
    )


def extra_reads(layers, panels):
    """Allow extra reads only at intermediate sizes. End with zero reads."""
    from .exchange import feasible41

    @lru_cache(None)
    def cost4(x):
        if x in layers[4]:
            return 2
        return 3 if all(feasible41(row, x, 3) for row in panels.values()) else 4

    result = []
    for x in layers[2]:
        rows = []
        for z in layers[5]:
            if x & ~z:
                continue
            for bit in atoms(z & ~x):
                y = x | bit
                for other in atoms(z & ~y):
                    w = y | other
                    depths = (3 if y in layers[3] else 4, cost4(w))
                    rows.append((sum(depths) - 5, depths, ids(y), ids(w), ids(z)))
        counts = Counter(f"{a}_{b}" for _, (a, b), *rest in rows)
        result.append(
            dict(
                start=ids(x),
                counts=dict(counts),
                minimum=min(rows)[0] if rows else None,
                example=[*min(rows)[2:]] if rows else [],
            )
        )
    print("extra reads", Counter(r["minimum"] for r in result), flush=True)
    return result


def run(name, Z, b):
    F, data, _ = setup40(name, Z, b)
    panels = charts(F, data)
    layers = {
        k: catalogs(panels, data, d, k, len(F))
        for k, d in ((2, 4), (3, 3), (4, 2), (5, 0))
    }
    out = network(layers)
    print(name, "all nested paths:", out["nested"], flush=True)
    for k, rows in out["retention"].items():
        print(
            name,
            k,
            "costs:",
            Counter(r["total_change"] for r in rows),
            "local:",
            Counter(r["minimum_change"] for r in rows),
            "degrees:",
            Counter(r["options"] for r in rows),
            flush=True,
        )
    print(name, "bad prefixes:", [r["start"] for r in out["incompatible"]], flush=True)
    return out, extra_reads(layers, panels)


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    result = {str(name): run(name, Z, b) for name in (334, 336, 341)}
    for j, filename in enumerate(["catalog42.json", "slack42.json"]):
        section = {k: v[j] for k, v in result.items()}
        path = ROOT / filename
        if path.exists():
            assert section == json.loads(path.read_bytes())
        else:
            path.write_text(json.dumps(section, indent=1) + "\n", encoding="utf8")
