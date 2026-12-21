"""Which observations affect an optimal endpoint at a given time?
Exhaustive diagnostic for two known scoring functions on the same state space.
Each action changes up to three classes. Staying put is allowed.
"""

from .exchanges import *
import json


def interval(G, starts):
    return starts.union(*(G[i] for i in starts))


def diagnose(G, A, B, steps):
    # Enumerate possible endpoints after <= k moves. For k=2 or more
    # only maxima distinct on the two objectives can create regret.
    n = len(G)
    u, v = max(A), max(B)
    shared = {i for i in range(n) if A[i] == u and B[i] == v}
    close = shared.copy()
    for _ in range(steps):
        close = interval(G, close)
    H = Counter({0: len(close)})
    tied = Counter({0: sum(A[i] == B[i] for i in close)})
    witnesses = []
    paid = Counter()
    move = Counter()
    example = []

    def measure(L):
        x = max(map(A.__getitem__, L))
        y = max(map(B.__getitem__, L))
        # Worst-case regret of a single deterministic endpoint.
        gap = min(max(x - A[j], y - B[j]) for j in L)
        return gap, x, y

    for i in range(n):
        if i in close:
            continue
        L = {i}
        for _ in range(steps):
            L = interval(G, L)
        gap, x, y = measure(L)
        H[gap] += 1
        if A[i] != B[i]:
            continue
        tied[gap] += 1
        if not gap:
            continue
        # Charge one full move for a non-moving read of a neighbour.
        # Alternatively move there irreversibly and observe its score on arrival.
        # These are complete two-turn decision trees under deterministic scoring.
        if steps == 2:
            first = G[i] | {i}
            if any(A[j] != B[j] for j in first):
                price = max(
                    x - max(map(A.__getitem__, first)),
                    y - max(map(B.__getitem__, first)),
                )
                paid[str((gap, price))] += 1
            else:
                paid["unavailable"] += 1

            def after(j):
                last = G[j] | {j}
                if A[j] == B[j]:
                    return min(max(x - A[k], y - B[k]) for k in last)
                return max(
                    x - max(map(A.__getitem__, last)), y - max(map(B.__getitem__, last))
                )

            value, pivot = min((after(j), j) for j in first)
            if value > gap:
                raise ValueError("can ignore the observation")
            # Independent reverse reachability. For any improvement a pivot
            # must separate the worlds, since a common endpoint is impossible.
            # Mark pivots reaching each target set, then intersect them.
            for h in range(gap):
                accepting = []
                stationary = []
                for scores, target in [(A, x), (B, y)]:
                    good = {j for j in L if scores[j] >= target - h}
                    accepting.append(interval(G, good) & first)
                    stationary.append(bool(good & first))
                informed = any(A[j] != B[j] for j in accepting[0] & accepting[1])
                if informed != (value <= h):
                    raise ValueError("reverse two-turn cover")
                if any(A[j] != B[j] for j in first) and all(stationary) != (price <= h):
                    raise ValueError("reverse stationary cover")
            move[str((gap, value))] += 1
            if not example and value < gap:
                last = G[pivot] | {pivot}
                best = [max(sorted(last), key=F.__getitem__) for F in [A, B]]
                if A[pivot] == B[pivot]:
                    raise ValueError("uninformative choice")
                example = [[j, A[j], B[j]] for j in [i, pivot] + best]
        # If a common maximizer does not exist, at least one candidate
        # must distinguish the two score maps. Find one by largest separation.
        if len(witnesses) < 1 or gap > witnesses[-1]["regret"]:
            probe = max(sorted(L), key=lambda j: abs(A[j] - B[j]))
            best = [min(j for j in L if F[j] == z) for F, z in [(A, x), (B, y)]]
            if A[probe] == B[probe] or best[0] == best[1]:
                raise ValueError("missing witness")

            def scores(j):
                return [j, A[j], B[j]]

            witnesses.append(
                dict(
                    start=scores(i),
                    probe=scores(probe),
                    alternatives=list(map(scores, best)),
                    regret=gap,
                    size=len(L),
                )
            )
    if sum(H.values()) != n or sum(tied.values()) != sum(a == b for a, b in zip(A, B)):
        raise ValueError("count")
    return dict(
        regret=H,
        same_start=tied,
        witness=witnesses[-1:],
        paid=paid,
        move=move,
        adaptive=example,
    )


def run_endpoint(path):
    a, b, _ = seed(path)
    z = bundles(a)
    result = {}
    twins = json.loads((ROOT / "transport.json").read_bytes())
    for k, r in twins.items():
        i, j = int(k), r["twin"]
        if i >= j:
            continue
        V, A = states(z[i], b)
        W, B = states(z[j], b)
        if V != W:
            raise ValueError("different spaces")
        G = graph(len(V), fibers(V, 3))
        row = dict(best=[A.index(max(A)), B.index(max(B))], times={})
        for t in [1, 2, 3]:
            q = diagnose(G, A, B, t)
            row["times"][t] = q
            print(i, j, t, q, flush=True)
        result[f"{i},{j}"] = row
    static = json.loads(json.dumps(result))
    for row in static.values():
        for item in row["times"].values():
            for field in ("paid", "move", "adaptive"):
                del item[field]
    put(ROOT / "endpoints.json", static)
    put(ROOT / "recourse.json", result)


if __name__ == "__main__":
    run_endpoint(Path(sys.argv[1]))
