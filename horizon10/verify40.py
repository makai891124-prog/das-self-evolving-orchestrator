"""Verify the late-outage exclusions directly, and contrast early notification."""

from .outage import *


def check40(F, one, two, pair, goal, reads, d, k):
    n = (1 << len(goal)) - 1

    def score(t):
        return sum((x >= g) << j for j, (x, g) in enumerate(zip(F[t], goal)))

    permanent = {score(t) for t in one}
    surviving = [permanent | ({score(t)} if t in two else set()) for t in pair]
    qs = {
        sum((x <= c) << j for j, x in enumerate(F[t])) for t in reads for c in F[t]
    } - {n}

    @lru_cache(None)
    def win(v):
        return all(any(z & v == v for z in pool) for pool in surviving)

    @lru_cache(None)
    def search(a, b, h, r):
        if win(a | b):
            return True
        if not h or (not r and h == 1 and not win(a)):
            return False
        for s in qs:
            if (
                r
                and search(a & s, b & s, h - 1, r - 1)
                and search(a & ~s, b & ~s, h - 1, r - 1)
            ):
                return True
            if search(a & s, (b & s) | (a & ~s), h - 1, r) and search(
                a & ~s, (b & ~s) | (a & s), h - 1, r
            ):
                return True
        return False

    got = search(n, 0, d, k)
    win.cache_clear()
    search.cache_clear()
    return got


def verify40(name, Z, b):
    F, data, options = setup40(name, Z, b)
    record = json.loads((ROOT / ("outage" + str(name) + ".json")).read_bytes())
    assert record["options"] == options
    results = []
    for row in record["panels"]:
        d, k = row["d"], row["k"]
        if d != 5 or k < 2:
            continue
        checked = set()
        for x, y, i in row["excluded"]:
            one, two, goal, q, _ = data[i]
            pair = (x, y)
            cut = (i, tuple(t for t in pair if t in two))
            if cut not in checked:
                assert not check40(F, one, two, pair, goal, q, d, k)
                checked.add(cut)
        # Early notification permits a different question tree for each survivor.
        early = []
        for t in options:
            for i, (one, two, goal, q, _) in data.items():
                if (
                    solve39(F, goal, q, one | ({t} if t in two else set()))(d, k)
                    is None
                ):
                    break
            else:
                early.append(t)
        assert all(x in early and y in early for x, y in row["success"])
        allpairs = set(combinations(options, 2))
        assert len(row["success"]) + len(row["excluded"]) == len(allpairs)
        assert allpairs == set(map(tuple, row["success"])) | {
            (x, y) for x, y, _ in row["excluded"]
        }
        print(
            name,
            k,
            len(row["excluded"]),
            len(checked),
            early,
            len(row["success"]),
            flush=True,
        )
        results.append(
            dict(k=k, early=early, late=row["success"], exclusions=len(row["excluded"]))
        )
    return results


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    put(ROOT / "timing40.json", {str(i): verify40(i, Z, b) for i in (334, 336, 341)})
