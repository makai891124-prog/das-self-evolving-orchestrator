"""Check the lower bound by raw two-step execution with only two signals merged.
No SAT call is used in this file.
"""

from .alphabet import *


def attainable(G, F, i, v, merge):
    for j in sorted(G[i] | {i}):
        seen = {}
        for a, x in enumerate(F[j]):
            y = merge.get(x, x)
            if y not in seen:
                seen[y] = set(G[j]) | {j}
            seen[y] = {k for k in seen[y] if F[k][a] >= v[a]}
            if not seen[y]:
                break
        else:
            return j, {key: min(values) for key, values in seen.items()}
    return None


def verify(path, certificate):
    a, b, _ = seed(path)
    Z = bundles(a)
    x = Z[certificate["case"]]
    V, _ = states(x, b)
    G = graph(len(V), fibers(V, 3))
    # Rescore complete squares using ordinary ordered symbol pairs.
    D = max(packing(m for _, m in near(x, b, ALL, 0, 0, 0)), key=len)
    A = [Z[v] for v in certificate["worlds"]]
    full = []
    for v in V:
        c = [-1] * 100
        for k, m in enumerate(tuple(D) + v):
            for p in cells(m):
                c[p] = k
        if check([c] * 3) != 10:
            raise ValueError("square")
        full.append(tuple(pairs(z, b) + pairs(z, c) + pairs(b, c) for z in A))
    clique = certificate["clique"]
    if len(set(clique)) != len(clique):
        raise ValueError("repeat")
    required = set(combinations(sorted(clique), 2))
    code = {
        int(k): v
        for k, v in json.loads((ROOT / "codes.json").read_bytes())["code"].items()
    }
    if set(code.values()) != set(range(len(clique))):
        raise ValueError("size")
    for (u, v), i, goal in certificate["lower"]:
        required.remove((u, v))
        if not attainable(G, full, i, goal, {}):
            raise ValueError("unattainable even with feedback")
        if attainable(G, full, i, goal, {u: v}):
            raise ValueError("false edge")
        if not attainable(G, full, i, goal, code):
            raise ValueError("wrong colour")
    if required:
        raise ValueError("incomplete clique")
    print("raw lower certificate", clique, len(certificate["lower"]), flush=True)


if __name__ == "__main__":
    verify(Path(sys.argv[1]), json.loads((ROOT / "separation.json").read_bytes()))
