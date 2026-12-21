"""Exact exchange graph of maximum-zero residuals. States are unlabelled."""

from horizon10.compatibility import (
    ALL,
    near,
    packing,
    read_bound,
    bundles,
    seed,
    pairs,
    put,
)
from itertools import combinations
from pathlib import Path
from collections import Counter, defaultdict, deque
from heapq import heappop, heappush
from functools import lru_cache
import sys

ROOT = Path(__file__).resolve().parent


def states(a, b):
    z = packing(m for _, m in near(a, b, ALL, 0, 0, 0))
    best = max(map(len, z))
    fixed = [x for x in z if len(x) == best]
    if len(fixed) != 1:
        raise ValueError("nonunique maximum")
    free = ALL ^ sum(fixed[0])
    cost = {m: v for v, m in near(a, b, free, 0, 18, 0) if v}
    by_cell = defaultdict(list)
    for m in cost:
        bits = m
        while bits:
            lo = bits & -bits
            bits -= lo
            by_cell[lo].append(m)

    def cover(left):
        if left == 0:
            yield ()
            return
        for m in by_cell[left & -left]:
            if m & left == m:
                for tail in cover(left ^ m):
                    yield tuple(sorted((m,) + tail))

    vertices = sorted(cover(free))
    if len(vertices) != len(set(vertices)):
        raise ValueError("duplicate")
    top = 200 + pairs(a, b)
    return vertices, [top - sum(cost[m] for m in v) for v in vertices]


@lru_cache(None)
def odd(mask):
    perm = [(mask >> (10 * i) & 1023).bit_length() - 1 for i in range(10)]
    if sorted(perm) != list(range(10)):
        raise ValueError("line")
    return sum(a > b for a, b in combinations(perm, 2)) % 2


def fibers(V, r):
    if not 2 <= r <= len(V[0]):
        raise ValueError("order")
    index = defaultdict(list)
    for i, v in enumerate(V):
        for anchor in combinations(v, len(v) - r):
            index[anchor].append(i)
    return list(index.values())


def graph(n, F):
    links = [set() for i in range(n)]
    for block in F:
        for i in block:
            links[i].update(block)
    for i, L in enumerate(links):
        L.discard(i)
    return links


def components(G):
    out = []
    seen = set()
    for i in range(len(G)):
        if i in seen:
            continue
        todo = [i]
        part = []
        seen.add(i)
        while todo:
            v = todo.pop()
            part.append(v)
            for w in G[v]:
                if w not in seen:
                    todo.append(w)
                    seen.add(w)
        out.append(part)
    return out


def escapes(G, S):
    # Maximum bottleneck score along paths to any global optimum.
    best = max(S)
    cap = [-1] * len(S)
    dist = [-1] * len(S)
    Q = deque()
    heap = []
    for i, s in enumerate(S):
        if s == best:
            dist[i] = 0
            Q.append(i)
            cap[i] = s
            heappush(heap, (-s, i))
    while Q:
        i = Q.popleft()
        for j in G[i]:
            if dist[j] < 0:
                dist[j] = dist[i] + 1
                Q.append(j)
    while heap:
        v, i = heappop(heap)
        if cap[i] != -v:
            continue
        for j in G[i]:
            t = min(-v, S[j])
            if t > cap[j]:
                cap[j] = t
                heappush(heap, (-t, j))
    # Independent check by threshold connectivity.
    for h in sorted(set(S)):
        todo = [i for i, x in enumerate(S) if x == best]
        seen = set(todo)
        while todo:
            i = todo.pop()
            for j in G[i]:
                if j not in seen and S[j] >= h:
                    todo.append(j)
                    seen.add(j)
        if seen != {i for i, c in enumerate(cap) if c >= h}:
            raise AssertionError("threshold")
    return dist, cap


def inspect(V, S, r):
    F = fibers(V, r)
    G = graph(len(V), F)
    signs = [sum(odd(m) for m in v) % 2 for v in V]
    parts = components(G)
    cross = sum(signs[i] != signs[j] for i, N in enumerate(G) for j in N) // 2
    if r == 2 and cross:
        raise ValueError("sign")
    dist, cap = escapes(G, S)
    depth = Counter()
    strict = Counter()
    weak = Counter()
    peak = max(S)
    for i, N in enumerate(G):
        if S[i] == peak:
            continue
        d = S[i] - cap[i] if cap[i] >= 0 else -1
        depth[d] += 1
        top = max([S[j] for j in N], default=-1)
        if top <= S[i]:
            weak[d] += 1
        if top < S[i]:
            strict[d] += 1
    return dict(
        edges=sum(map(len, G)) // 2,
        fibers=Counter(map(len, F)),
        components=Counter(map(len, parts)),
        parity=Counter(signs),
        cross=cross,
        distance=Counter(dist),
        depth=depth,
        weak=weak,
        strict=strict,
    )


def run(path):
    a, b, _ = seed(path)
    versions = bundles(a)
    result = {}
    for tag, x in [("AB", a)] + [
        (str(v["pair"][0]), versions[v["pair"][0]]) for v in read_bound()["freed"]
    ]:
        V, S = states(x, b)
        row = dict(n=len(V), scores=Counter(S), moves={})
        for r in (2, 3):
            data = inspect(V, S, r)
            print(
                tag,
                r,
                len(V),
                data["edges"],
                sum(data["components"].values()),
                data["cross"],
                data["distance"],
                data["depth"],
                flush=True,
            )
            row["moves"][r] = data
        result[tag] = row
    put(ROOT / "exchanges.json", result)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
