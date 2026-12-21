"""Hold the terminal set and full target vector fixed, separate sensor from pivot."""

from .anchored import *
from itertools import product


def partition(y):
    return tuple(sorted(sum(1 << k for k in g) for g in laws(y)))


ALL = sorted(
    {partition(p) for p in product(range(4), repeat=4)}, key=lambda v: (len(v), v)
)
FULL = ALL[-1]


def analyze(F, S):
    profiles = [partition(y) for y in F]
    counts = {k: Counter() for k in ("23", "32", "swap")}
    details = {}
    for i, T in enumerate(S[3]):
        target = tuple(map(max, zip(*(F[t] for t in T))))
        # For each of the four hidden environments, which terminals attain its best score?
        masks = {t: sum(1 << k for k in range(4) if F[t][k] == target[k]) for t in T}
        if 15 in masks.values():
            counts["swap"]["static"] += 1
            continue
        status = []
        for p, q in [(2, 3), (3, 2)]:
            label = str(p) + str(q)
            pivots = sorted(S[p][i])
            possible = set(profiles[j] for j in pivots)
            if set(possible) - set(ALL):
                raise ValueError("invalid signal partition")
            cm = counts[label]
            best = 5
            coupled = remote = False
            missed = None
            for j in pivots:
                avail = {masks[h] for h in S[q][j] & T}
                if reduce(or_, avail, 0) != 15:
                    continue
                can = {z for z in range(1, 16) if any((x & z) == z for x in avail)}
                valid = [v for v in ALL if can.issuperset(v)]
                best = min(best, len(valid[0]))
                coupled |= profiles[j] in valid
                remote |= any(v in possible for v in valid)
                for coarse in valid:
                    if coarse not in possible:
                        continue
                    bad = next(
                        (
                            v
                            for v in ALL
                            if v in possible and len(v) > len(coarse) and v not in valid
                        ),
                        None,
                    )
                    if bad and missed is None:
                        missed = (j, coarse, bad)
            st = (
                "local"
                if coupled
                else "independent" if remote else "oracle" if best < 5 else "action"
            )
            cm[st] += 1
            cm["need_" + (str(best) if best < 5 else "impossible")] += 1
            status.append(st)

            def direct(j, a):
                return all(
                    any(all(F[t][k] >= target[k] for k in g) for t in T & S[q][j])
                    for g in laws(F[a])
                )

            def sensor(r):
                return next(h for h in pivots if profiles[h] == r)

            if missed:
                cm["more_symbols_lose"] += 1
                key = label + "_contrast"
                if key not in details:
                    j, c, b = missed
                    u, v = sensor(c), sensor(b)
                    if not direct(j, u) or direct(j, v):
                        raise ValueError("count witness")
                    details[key] = dict(
                        start=i,
                        target=target,
                        pivot=j,
                        works=u,
                        loses=v,
                        y=F[u],
                        z=F[v],
                        options=len(T & S[q][j]),
                    )
            if label + st not in details:
                if any(direct(j, j) for j in pivots) != coupled:
                    raise ValueError("coupled")
                if (
                    any(
                        direct(j, a)
                        for j in pivots
                        for a in {sensor(r) for r in possible}
                    )
                    != remote
                ):
                    raise ValueError("independent")
                details[label + st] = dict(
                    start=i, target=target, required=best if best < 5 else None
                )
        counts["swap"]["/".join(status)] += 1
    if sum(counts["swap"].values()) != len(F):
        raise ValueError("loss")
    return dict(counts=counts, witnesses=details)


def study(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    report = {}
    for name, d in json.loads((ROOT / "alphabet.json").read_bytes()).items():
        V, _ = states(Z[int(name)], b)
        U = totals(V, b)
        F = []
        for i in d["worlds"]:
            top = 200 + pairs(Z[i], b)
            F.append([top - v - u for v, u in zip(totals(V, Z[i]), U)])
        F = list(zip(*F))
        S = {
            k: [q | {j} for j, q in enumerate(graph(len(V), fibers(V, k)))]
            for k in [2, 3]
        }
        report[name] = analyze(F, S)
        print(name, report[name]["counts"], flush=True)
    put(ROOT / "alignment.json", report)


if __name__ == "__main__":
    study(Path(sys.argv[1]))
