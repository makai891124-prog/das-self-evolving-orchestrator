"""Compare the same reachable terminal set. All final points must be in the
original three-line neighbourhood. Either schedule can reach every one by waiting."""

from .width import *
from .when import join


def anchored(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    report = {}
    for name, worlds in json.loads((ROOT / "alphabet.json").read_bytes()).items():
        V, _ = states(Z[int(name)], b)
        U = totals(V, b)
        F = []
        for i in worlds["worlds"]:
            top = 200 + pairs(Z[i], b)
            F.append([top - v - u for v, u in zip(totals(V, Z[i]), U)])
        F = list(zip(*F))
        S = {
            k: [q | {j} for j, q in enumerate(graph(len(V), fibers(V, k)))]
            for k in [2, 3]
        }
        counts = Counter()
        witnesses = {}
        for i, T in enumerate(S[3]):
            plain = list(front(F[t] for t in T))
            if tuple(map(max, zip(*plain))) in plain:
                continue
            first = join(plain, F[i])
            if first != plain:
                counts["early"] += 1
            late = {}
            for p, q in [(2, 3), (3, 2)]:
                key = str(p) + str(q)
                tips = {}
                for j in sorted(S[p][i]):
                    last = T & S[q][j]
                    if len(last) == 1:
                        continue
                    for v in join(front(F[t] for t in last), F[j]):
                        tips.setdefault(v, j)
                late[key] = list(front(plain + list(tips)))
                if late[key] != plain:
                    counts[key] += 1
                if not all(covers(late[key], v) for v in first) and key == "23":
                    raise ValueError("wait available")
                if depth(late[key]) < depth(plain):
                    counts[key + "_regret"] += 1
                if any(not covers(first, v) for v in late[key]):
                    counts[key + "_improves_on_early"] += 1
                if any(not covers(late[key], v) for v in first):
                    counts[key + "_loses_early"] += 1
            for p, q in [("23", "32"), ("32", "23")]:

                def reaches(j, key, v):
                    return all(
                        any(
                            all(F[h][k] >= v[k] for k in block)
                            for h in T & S[int(key[1])][j]
                        )
                        for block in laws(F[j])
                    )

                only = [v for v in late[p] if not covers(late[q], v)]
                if only:
                    counts["exclusive_" + p] += 1
                    if p not in witnesses:
                        v = only[0]
                        pivot = next(
                            j for j in sorted(S[int(p[0])][i]) if reaches(j, p, v)
                        )
                        if any(reaches(j, q, v) for j in S[int(q[0])][i]):
                            raise ValueError("rival succeeds")
                        witnesses[p] = dict(
                            start=i,
                            goal=v,
                            pivot=pivot,
                            initial=F[i],
                            observed=F[pivot],
                            terminal_count=len(T),
                        )
        if counts["early"] != 4124:
            raise ValueError("anchor mismatch")
        report[name] = dict(counts=counts, examples=witnesses)
        print(name, counts, witnesses, flush=True)
    put(ROOT / "anchored.json", report)


if __name__ == "__main__":
    anchored(Path(sys.argv[1]))
