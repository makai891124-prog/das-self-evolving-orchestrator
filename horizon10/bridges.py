"""Release the first two squares. Exact two-hop trade closure under six prescribed lines."""

from .options import *
from .trade import trades, check
from functools import lru_cache


@lru_cache(None)
def cells(mask):
    return tuple(i for i in range(100) if mask >> i & 1)


def fee(q, mask):
    return 10 - len({q[i] for i in cells(mask)})


def loss(q, D):
    return sum(fee(q, v) for v in D)


def cost0(q, D):
    return all(len({q[i] for i in cells(m)}) == 10 for m in D)


def crawl(q, D):
    # Full radius two. Retain a least-cost bridge for each compatible target.
    parents = bundles(q)
    alt = {}
    for p in parents:
        r = loss(p, D)
        for x in trades(p):
            if cost0(x, D) and (x not in alt or r < alt[x][0]):
                alt[x] = (r, p)
    direct = {p for p in parents if cost0(p, D)}
    assert direct.issubset(alt)
    per = {
        k: sum(v[0] == k for v in alt.values())
        for k in sorted({z[0] for z in alt.values()})
    }
    for x in alt:
        if check([x] * 3) != 10:
            raise ValueError("nonlatin")
    # Does refusing any intermediate damage leave the direct set closed?
    closed = all(x in direct for x, (d, p) in alt.items() if d == 0)
    return (
        sorted(alt),
        dict(first=len(direct), closed=closed, n=len(alt), barrier=per),
        alt,
    )


def totals(V, X):
    fixed = {m: fee(X, m) for v in V for m in v}
    return [sum(fixed[m] for m in v) for v in V]


def summary_twin(z, w, D, V):
    A, a, ra = crawl(z, D)
    B, b, rb = crawl(w, D)
    print("crawl", a, b, flush=True)
    H = [totals(V, q) for q in A]
    K = [totals(V, q) for q in B]
    mix = Counter()
    winners = Counter()
    best = {}
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            p = pairs(x, y)
            S = [200 + p - u - v for u, v in zip(H[i], K[j])]
            v = max(S)
            winners.update(k for k, r in enumerate(S) if r == v)
            key = (ra[x][0], rb[y][0])
            mix[str((key, v))] += 1
            if str(key) not in best or v > best[str(key)]["score"]:
                best[str(key)] = dict(
                    score=v, maxima=S.count(v), choice=S.index(v), pair=p, first=[i, j]
                )
    return dict(
        A=a,
        B=b,
        pairs=len(A) * len(B),
        profile=mix,
        peak_count=len(winners),
        leading=winners.most_common(4),
        best=best,
    )


def study(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    book = {}
    for k, t in json.loads((ROOT / "transport.json").read_bytes()).items():
        if int(k) > t["twin"]:
            continue
        x = Z[int(k)]
        V, S = states(x, b)
        D = max(packing(m for _, m in near(x, b, ALL, 0, 0, 0)), key=len)
        if sum(D) + sum(V[0]) != ALL:
            raise ValueError("partition")
        row = summary_twin(a, b, D, V)
        book[k] = row
        print(k, row["pairs"], row["peak_count"], row["leading"], flush=True)
    put(ROOT / "bridges.json", book)


if __name__ == "__main__":
    study(Path(sys.argv[1]))
