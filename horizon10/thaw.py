"""Test a suspected local peak by allowing earlier agreements to be exchanged."""

from .exchanges import *
from functools import lru_cache


def harvest(x, y, V, S):
    frozen = max(packing(m for _, m in near(x, y, ALL, 0, 0, 0)), key=len)
    G = graph(len(V), fibers(V, 3))
    d, cap = escapes(G, S)
    traps = [i for i in range(len(V)) if 0 <= cap[i] < S[i]]

    def fee(m):
        return 20 - sum(len({v[j] for j in range(100) if m >> j & 1}) for v in (x, y))

    @lru_cache(None)
    def alternatives(old):
        space = sum(old)
        # Count only true changes of exactly these classes.
        choices = [(k, m) for k, m in near(x, y, space, 0, 18, 0) if m not in old]
        idx = defaultdict(list)
        for k, m in choices:
            r = m
            while r:
                bit = r & -r
                r -= bit
                idx[bit].append((k, m))

        def rec(free):
            if not free:
                yield ()
                return
            for k, m in idx[free & -free]:
                if m & free == m:
                    for a in rec(free ^ m):
                        yield ((k, m),) + a

        rows = list(rec(space))
        if not rows:
            return 0, 0, None
        w = min(rows, key=lambda a: sum(z for z, _ in a))
        gain = sum(map(fee, old)) - sum(z for z, _ in w)
        return len(rows), gain, w

    result = []
    for i in traps:
        best = {}
        sizes = Counter()
        v = tuple(frozen) + V[i]
        for k in (2, 3):
            for chosen in combinations(range(len(v)), k):
                old = tuple(v[t] for t in chosen)
                n, gain, new = alternatives(tuple(sorted(old)))
                if not n:
                    continue
                key = k, sum(t < len(frozen) for t in chosen)
                sizes[key] += n
                if key not in best or best[key]["gain"] < gain:
                    if sum(m for _, m in new) != sum(old):
                        raise ValueError("union")
                    best[key] = dict(
                        gain=gain,
                        positions=chosen,
                        replacement=[hex(m) for _, m in new],
                    )
        result.append(
            dict(
                i=i,
                score=S[i],
                counts={str(k): v for k, v in sizes.items()},
                best={str(k): v for k, v in best.items()},
            )
        )
        print(i, S[i], [(k, sizes[k], v["gain"]) for k, v in best.items()], flush=True)
    return result


def main(path):
    a, b, _ = seed(path)
    variants = bundles(a)
    results = {}
    for r in read_bound()["freed"]:
        i = r["pair"][0]
        x = variants[i]
        V, S = states(x, b)
        results[str(i)] = harvest(x, b, V, S)
    put(ROOT / "thaw.json", results)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
