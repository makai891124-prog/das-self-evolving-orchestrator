"""Time propagation by shared partial colourings. Compute in natural numbers,
compare with one explicit step of the integral Gram kernel and with the
ordinary simple graph. No real-valued spectral threshold is involved."""

from .exchanges import *
from math import comb


def multiply(values, blocks):
    y = [0] * len(values)
    for line in blocks:
        x = sum(values[i] for i in line)
        for i in line:
            y[i] += x
    return y


def paths(V, S, r):
    n = len(V)
    F = fibers(V, r)
    G = graph(n, F)
    target = S.index(max(S))
    dist, cap = escapes(G, S)
    v = [0] * n
    v[target] = 1
    arrivals = [0 if i == target else -1 for i in range(n)]
    snapshots = []
    for t in range(1, 13):
        v = multiply(v, F)
        if t == 1:
            if v != [comb(len(set(V[target]) & set(q)), len(q) - r) for q in V]:
                raise ValueError("Gram mismatch")
        for i, z in enumerate(v):
            if z and arrivals[i] < 0:
                arrivals[i] = t
        if t in (1, 2, 3, 6, 12):
            snapshots.append(
                dict(
                    time=t,
                    walks=sum(v),
                    support=sum(x > 0 for x in v),
                    return_paths=v[target],
                )
            )
    if arrivals != dist:
        raise ValueError("support mismatch")
    # Find shortest paths that sacrifice as little score as possible.
    # Record next vertices in the same canonical order as exchanges.py.
    witnesses = []
    if r == 3:
        for i in range(n):
            if cap[i] == S[i]:
                continue
            parent = {i: None}
            q = deque([i])
            while target not in parent:
                p = q.popleft()
                for j in sorted(G[p]):
                    if S[j] >= cap[i] and j not in parent:
                        q.append(j)
                        parent[j] = p
            route = [target]
            while route[-1] != i:
                route.append(parent[route[-1]])
            route.reverse()
            if min(S[j] for j in route) != cap[i]:
                raise ValueError("witness")
            witnesses.append(
                dict(
                    vertices=route,
                    scores=[S[j] for j in route],
                    common=[
                        [hex(m) for m in sorted(set(V[u]) & set(V[v]))]
                        for u, v in zip(route, route[1:])
                    ],
                )
            )
    return dict(
        anchors=len(F), nonzero=sum(map(len, F)), snapshots=snapshots, escapes=witnesses
    )


def run_study(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    cache = {}
    result = {}
    for case in read_bound()["freed"]:
        i = case["pair"][0]
        V, S = states(Z[i], b)
        mask = sum(V[0])
        result[str(i)] = {}
        if mask in cache:
            j, W, T = cache[mask]
            if V != W:
                raise ValueError("support")
            result[str(i)]["twin"] = j
            result[str(j)]["twin"] = i
            for k, orig, alt in [(i, S, T), (j, T, S)]:
                result[str(k)]["same_scores"] = sum(x == y for x, y in zip(orig, alt))
        else:
            cache[mask] = (i, V, S)
        result[str(i)] = {
            **result.get(str(i), {}),
            "levels": {r: paths(V, S, r) for r in (2, 3)},
        }
    # Record the anchor collisions after building the two transfer operators.
    put(ROOT / "transport.json", result)


if __name__ == "__main__":
    run_study(Path(sys.argv[1]))
