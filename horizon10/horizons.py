"""The pivot must be chosen before the delayed initial reading becomes available.
Compare same targets first. Only then expand the contract.
"""

from .codes import *
from itertools import combinations, product
import z3


def bad_sets(P, v):
    # A forbidden group cannot share its action for this pivot.
    failures = []
    for size in range(1, len(v) + 1):
        for w in combinations(range(len(v)), size):
            if any(set(h) <= set(w) for h in failures):
                continue
            if not any(all(q[k] >= v[k] for k in w) for q in P):
                failures.append(w)
    return failures


def constraint(P, G, F, i, v):
    variants = {}
    for j in sorted(G[i] | {i}):
        if any(not any(q[k] >= val for q in P[j]) for k, val in enumerate(v)):
            continue
        banned = bad_sets(P[j], v)
        if not banned:
            return {(): j}
        pairs = set()
        for w in banned:
            a = tuple(sorted(set(F[i][k] for k in w)))
            b = tuple(sorted(set(F[j][k] for k in w)))
            if len(a) == 1 and len(b) == 1:
                break
            pairs.add((a if len(a) > 1 else (), b if len(b) > 1 else ()))
        else:
            variants.setdefault(tuple(sorted(pairs)), j)
    if not variants:
        raise ValueError("lost contract")
    return variants


def problems(systems):
    for name, G, F, T in systems:
        P = [tuple(front(F[k] for k in e | {j})) for j, e in enumerate(G)]
        ideal = [tuple(max(v) for v in zip(*p)) for p in P]
        cases = defaultdict(list)
        for i, v, _, _ in T:
            cases[i].append(v)
        maxima = tuple(map(max, zip(*F)))
        joint = [j for j, v in enumerate(F) if v == maxima]
        layers = [set(joint)]
        while len(layers[-1]) < len(F):
            nxt = interval(G, layers[-1])
            if len(nxt) == len(layers[-1]):
                raise ValueError("unreachable")
            layers.append(nxt)
        panels = defaultdict(list)
        for i, N in enumerate(G):
            nodes = N | {i}
            # Independent candidate programs only matter when a common
            # unconditional endpoint cannot dominate all contingent ones.
            static = list(front(p for j in nodes for p in P[j]))
            best = list(front(ideal[j] for j in nodes))
            if best == static:
                if cases.get(i):
                    raise ValueError("wrong static")
                continue
            old = cases.get(i, [])
            full = list(
                front(
                    p
                    for j in nodes
                    for p, _ in joins(dict.fromkeys(P[j]), list(zip(F[i], F[j])))
                )
            )
            if not all(covers(full, v) for v in old):
                raise ValueError("nonmonotone")
            for tag, targets in [
                ("old", old),
                ("expanded", [v for v in full if not covers(static, v)]),
            ]:
                for v in targets:
                    variants = constraint(P, G, F, i, v)
                    panels[tag].append((i, v, variants))
            for v in old:
                u = tuple(x - 1 for x in v)
                if not covers(static, u):
                    panels["relax"].append((i, u, constraint(P, G, F, i, u)))
            if old:
                R = depth(static + old)
                q = tuple(max(col) - R for col in zip(*(static + old)))
                if not covers(static, q):
                    panels["regret"].append((i, q, constraint(P, G, F, i, q)))
        info = dict(
            sizes={k: len(v) for k, v in panels.items()},
            targets=len(T),
            reach=list(map(len, layers)),
            joint=joint,
        )
        print(name, info, flush=True)
        yield name, panels, info


def compressed(patterns, remember, tied):
    # Restrict one component of the encoder, then remove duplicates.
    cc = set()
    for row in patterns:
        variants = set()
        for alt in row:
            if not remember and any(not b for a, b in alt):
                continue
            rr = tuple(sorted({(a if remember else (), b) for a, b in alt}))
            variants.add(rr)
        if not variants:
            return None
        cc.add(tuple(sorted(variants)))
    return sorted(cc)


def encodings(patterns, r, s, tied=False):
    allrows = compressed(patterns, r > 1, tied)
    if allrows is None:
        return None
    buckets = [
        sorted({p for row in allrows for z in row for h in z for p in h[k]})
        for k in (0, 1)
    ]
    solver = z3.Solver()

    def variables(keys, n, prefix):
        B = {j: z3.Int(prefix + str(j)) for j in keys}
        for i, j in enumerate(keys):
            solver.add(B[j] >= 0, B[j] < min(i + 1, n))
        return B

    if tied:
        A = B = variables(sorted(set(buckets[0] + buckets[1])), r, "T")
    else:
        A = variables(buckets[0], r, "M")
        B = variables(buckets[1], s, "Y")
    for row in allrows:
        terms = []
        for variant in row:
            conjunction = []
            for a, b in variant:
                choices = [C[x] != C[L[0]] for L, C in [(a, A), (b, B)] for x in L[1:]]
                conjunction.append(z3.Or(choices))
            terms.append(z3.And(conjunction))
        solver.add(z3.Or(terms))
    outcome = solver.check()
    if outcome == z3.unsat:
        return None
    if outcome != z3.sat:
        raise ValueError("solver")
    # Canonicalize small codes across platforms. Keep separate normal forms for both times.
    for group, n in [(A, r)] if tied else [(A, r), (B, s)]:
        for j in group:
            for code in range(n):
                if solver.check(group[j] == code) == z3.sat:
                    solver.add(group[j] == code)
                    break
            else:
                raise ValueError("prefix")
    if solver.check() != z3.sat:
        raise ValueError("extension")
    model = solver.model()
    return [{v: model.eval(g).as_long() for v, g in C.items()} for C in [A, B]]


def validate(data, ctx, tag, code):
    A, B = code
    checked = 0
    for name, G, F, T in data:
        for i, v, variants in ctx[name][tag]:
            # Verify against actual graph edges instead of reading the constraints.
            def test(j):
                partition = defaultdict(list)
                for k in range(len(v)):
                    partition[A.get(F[i][k], 0), B.get(F[j][k], 0)].append(k)
                return all(
                    any(all(F[u][k] >= v[k] for k in z) for u in G[j] | {j})
                    for z in partition.values()
                )

            if not any(test(j) for j in sorted(variants.values())):
                raise ValueError("decoder replay")
            checked += 1
    return checked


def survey(path):
    data = generate(path)
    ctx = {}
    base = {}
    for name, panels, info in problems(data):
        ctx[name] = panels
        base[name] = info
    out = {}
    for tag in ["old", "regret", "relax", "expanded"]:
        patterns = sorted(
            {tuple(sorted(z)) for item in ctx.values() for i, v, z in item[tag]}
        )
        res = {}
        for r in [1, 2, 3, 4, 7, "tied"]:
            tied = r == "tied"
            for s in range(1, 11):
                code = encodings(patterns, s if tied else r, s, tied)
                if code is not None:
                    break
            key = str(r)
            if code is None:
                res[key] = dict(impossible_up_to=10)
            else:
                res[key] = dict(
                    minimum=s, encoder=code, passed=validate(data, ctx, tag, code)
                )
            print(tag, key, res[key].get("minimum"), flush=True)
        out[tag] = res
    put(ROOT / "horizons.json", dict(panels=base, models=out))


if __name__ == "__main__":
    survey(Path(sys.argv[1]))
