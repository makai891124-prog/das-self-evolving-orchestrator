"""Vary an action radius and the number of threshold reads without moving any goal."""

from .info import *
from collections import Counter


def trade(F, goal, env, sensors, menu):
    # event bits on worlds, menu bits on terminal indices
    hit = {k: 0 for k in env}
    for t in menu:
        for k in env:
            if F[t][k] >= goal[k]:
                hit[k] |= 1 << t
    full = sum(1 << k for k in env)
    split = {}
    for j in sorted(sensors):
        for c in sorted({F[j][k] for k in env})[:-1]:
            m = sum(1 << k for k in env if F[j][k] <= c)
            split.setdefault(m, (j, c))

    @lru_cache(None)
    def candidates(mask):
        acc = -1
        for a in atoms(mask):
            acc &= hit[a.bit_length() - 1]
            if not acc:
                break
        return acc

    @lru_cache(None)
    def search(mask, depth):
        common = candidates(mask)
        if common:
            return (common & -common).bit_length() - 1
        if not depth:
            return None
        seen = set()
        for bit, (j, c) in split.items():
            left = mask & bit
            right = mask ^ left
            if not left or not right or left in seen:
                continue
            seen.update((left, right))
            x = search(left, depth - 1)
            if x is None:
                continue
            y = search(right, depth - 1)
            if y is not None:
                return [j, c, x, y]
        return None

    cells = {tuple(F[j][k] for j in sorted(sensors)): 0 for k in env}
    for k in env:
        cells[tuple(F[j][k] for j in sorted(sensors))] |= 1 << k
    block = next((mask for mask in cells.values() if not candidates(mask)), None)
    if block:
        return dict(depth=-1, conflict=[a.bit_length() - 1 for a in atoms(block)])
    for d in range(len(cells)):
        tree = search(full, d)
        if tree is None:
            continue
        for k in env:
            t = tree
            while type(t) == list:
                j, c, x, y = t
                assert j in sensors
                t = x if F[j][k] <= c else y
            assert t in menu and F[t][k] >= goal[k]
        return dict(depth=d, tree=tree, constant=candidates(full).bit_count())
    raise ValueError("failed to separate observable classes")


def library(rows):
    # At a known start we may dispatch to any terminal in the shared catalog.
    reach = {}
    for ix, (start, options) in enumerate(rows.items()):
        for t in sorted(options):
            reach[t] = reach.get(t, 0) | (1 << ix)
    unique = {m: t for t, m in reach.items()}
    maximal = []
    for mask in sorted(unique, key=lambda m: -m.bit_count()):
        if not any(mask | k == k for k in maximal):
            maximal.append(mask)

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        pivot = min(atoms(mask), key=lambda a: sum(bool(a & m) for m in maximal))
        return min(
            ((unique[m],) + solve(mask & ~m) for m in maximal if pivot & m), key=len
        )

    sols = solve((1 << len(rows)) - 1)
    plan = {k: next(t for t in sols if t in options) for k, options in rows.items()}
    return dict(
        n=len(sols),
        catalog=sols,
        assignments=plan,
        choices=len(unique),
        maximal=len(maximal),
        best_single=max(k.bit_count() for k in maximal),
    )


def radius(name, Z, b):
    root = Z[name]
    D = max(packing(m for _, m in near(root, b, ALL, 0, 0, 0)), key=len)
    V, _ = states(root, b)
    prior = json.loads((ROOT / ("info" + str(name) + ".json")).read_bytes())["starts"]
    W = json.loads((ROOT / ("joint" + str(name) + ".json")).read_bytes())["worlds"]
    U = totals(V, b)
    F = []
    for k in W:
        top = 200 + pairs(Z[k], b) - loss(Z[k], D)
        F.append([top - u - v for u, v in zip(U, totals(V, Z[k]))])
    F = list(zip(*F))
    links = graph(len(V), fibers(V, 3))
    reads = graph(len(V), fibers(V, 2))
    log = {}
    stats = Counter()
    catalogs = {}
    for key, row in prior.items():
        i = int(key)
        one = links[i] | {i}
        two = one.union(*(links[t] for t in one))
        goal = tuple(map(max, zip(*(F[t] for t in one))))
        local = reads[i] | {i}
        union = tuple(W.index(w) for w in row["worlds"])
        details = {}
        for label, env in [("union", union), ("all", tuple(range(len(W))))]:
            out = {}
            for code, probes, pool in [
                ("original", local, one),
                ("longer", local, two),
                ("wider", one, one),
                ("unrestricted", local, set(range(len(V)))),
            ]:
                ans = trade(F, goal, env, probes, pool)
                if ans["depth"] == -1:
                    ans["conflict"] = [W[k] for k in ans["conflict"]]
                out[code] = ans
            if label == "union" and out["original"]["depth"] != row["depth"]:
                raise ValueError("v35")
            for code, ans in out.items():
                stats[label + "_" + code + "_" + str(ans["depth"])] += 1
                if (
                    type(ans.get("tree")) == int
                    and ans["tree"] not in one
                    and ans["tree"] in two
                ):
                    ans["via"] = min(one & links[ans["tree"]])
            available = {
                t for t, v in enumerate(F) if all(v[k] >= goal[k] for k in env)
            }
            for kind, reachable in [
                ("longer", available & two),
                ("unrestricted", available),
            ]:
                if len(reachable) != out[kind]["constant"]:
                    raise ValueError("catalog mismatch")
                catalogs.setdefault(label + "_" + kind, {})[i] = reachable
            details[label] = out
        log[i] = dict(one=len(one), two=len(two), data=details)
    print(name, stats, flush=True)
    lib = {k: library(v) for k, v in catalogs.items()}
    print(name, [(k, q["n"], q["best_single"]) for k, q in lib.items()], flush=True)
    return dict(worlds=W, counts=stats, starts=log, catalogs=lib)


if __name__ == "__main__":
    a, b, _ = seed(Path(sys.argv[1]))
    Z = bundles(a)
    for name in (334, 336, 341):
        put(ROOT / ("radius" + str(name) + ".json"), radius(name, Z, b))
