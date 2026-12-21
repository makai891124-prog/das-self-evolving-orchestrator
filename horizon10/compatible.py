"""Can a relation on pairs of worlds certify a common continuation?"""

from .alignment import *
from functools import lru_cache
from itertools import combinations

BITS = (1, 2, 4, 8)
GROUPS = range(1, 16)
MIX = [w for w in GROUPS if w.bit_count() > 2]
PAIRS = {
    w: tuple(a | b for a, b in combinations(BITS, 2) if (a | b) & w == a | b)
    for w in GROUPS
}
NEED = {w: tuple(1 << k for k in range(4) if (1 << k) & w) for w in GROUPS}


@lru_cache(None)
def properties(avail):
    can = frozenset(w for w in GROUPS if any(m & w == w for m in avail))
    pair = frozenset(w for w in GROUPS if all(x in can for x in NEED[w] + PAIRS[w]))
    openchain = any(
        (a | b) in can and (b | c) in can and (a | c) not in can
        for b in BITS
        for a, c in combinations([v for v in BITS if v != b], 2)
    )

    def min_blocks(ok):
        return next((len(p) for p in ALL if ok.issuperset(p)), 5)

    return can, pair, openchain, min_blocks(can), min_blocks(pair)


def analyze33(F, S):
    counts = Counter()
    witnesses = {}

    def record(key, i, j, target, masks, ids, **kwargs):
        if key in witnesses:
            return
        witnesses[key] = dict(
            start=i,
            pivot=j,
            goal=target,
            examples={
                str(m): min(t for t in ids if masks[t] == m)
                for m in sorted({masks[t] for t in ids})
            },
            **kwargs
        )

    for i, T in enumerate(S[3]):
        target = tuple(map(max, zip(*(F[t] for t in T))))
        gaps = {h: tuple(a - b for a, b in zip(target, F[h])) for h in T}
        masks = {
            h: sum(1 << k for k, d in enumerate(g) if d == 0) for h, g in gaps.items()
        }
        if 15 in masks.values():
            counts["static"] += 1
            continue
        flags = set()
        full, pair, chain, n, m = properties(frozenset(masks.values()))
        if chain:
            flags.add("chain")
        if pair != full:
            flags.add("pair_gap")
        if n != m:
            flags.add("alphabet_gap")
        regret = {1 << k: 0 for k in range(4)}
        for w in GROUPS:
            if w not in regret:
                slots = [k for k in range(4) if w & (1 << k)]
                regret[w] = min(max(v[k] for k in slots) for v in gaps.values())
        if {k for k, d in regret.items() if d == 0} != full:
            raise ValueError("support mismatch")
        for w in MIX:
            bound = max(regret[x] for x in PAIRS[w])
            loss = regret[w] - bound
            if loss < 0:
                raise ValueError("lower bound")
            if loss > 0:
                flags.add("positive_regret_gap")
                counts["worst_gap"] = max(counts["worst_gap"], loss)
                key = "gap" + str(loss)
                if key not in witnesses:
                    winners = {}
                    for k in PAIRS[w] + (w,):
                        winners[k] = min(
                            t
                            for t, g in gaps.items()
                            if max(d for idx, d in enumerate(g) if k & (1 << idx))
                            == regret[k]
                        )
                    witnesses[key] = dict(
                        start=i,
                        world_mask=w,
                        target=target,
                        best=regret[w],
                        pair_bound=bound,
                        actions={k: [h, F[h]] for k, h in winners.items()},
                    )
        # Identical probe position, same world scores, monotone action expansion.
        for j in sorted(S[2][i]):
            local = partition(F[j])
            info = []
            for q in (2, 3):
                last = S[q][j] & T
                a, b, _, n, m = properties(frozenset(masks[t] for t in last))
                info.append(a)
                if n == 5:
                    continue
                if a != b:
                    flags.add("fiber_" + str(q))
                if b.issuperset(local) and not a.issuperset(local):
                    flags.add("false_signal_" + str(q))
                    record(
                        "false_signal_" + str(q),
                        i,
                        j,
                        target,
                        masks,
                        last,
                        signal=F[j],
                        blocks=local,
                    )
                if m < n:
                    flags.add("fiber_alphabet_" + str(q))
            x, y = info
            if not x <= y:
                raise ValueError("lost action")
            if y.issuperset(local) and not x.issuperset(local):
                flags.add("rescue")
                if all(k in x for k in BITS):
                    flags.add("joint_rescue")
                    for q in (2, 3):
                        record(
                            "width" + str(q),
                            i,
                            j,
                            target,
                            masks,
                            S[q][j] & T,
                            signal=F[j],
                            blocks=local,
                        )
        counts.update(sorted(flags))
    return dict(counts=counts, witnesses=witnesses)


def run33(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    result = {}
    for name, d in json.loads((ROOT / "alphabet.json").read_bytes()).items():
        V, _ = states(Z[int(name)], b)
        U = totals(V, b)
        F = []
        for i in d["worlds"]:
            top = 200 + pairs(Z[i], b)
            F.append([top - v - u for v, u in zip(totals(V, Z[i]), U)])
        S = {
            k: [q | {j} for j, q in enumerate(graph(len(V), fibers(V, k)))]
            for k in [2, 3]
        }
        result[name] = analyze33(list(zip(*F)), S)
        print(name, result[name]["counts"], flush=True)
    put(ROOT / "compatible.json", result)


if __name__ == "__main__":
    run33(Path(sys.argv[1]))
