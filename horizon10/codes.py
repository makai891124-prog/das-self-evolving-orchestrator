"""Synthesize one observation alphabet over all targets using counterexamples.
A code depends on the observed number alone. Dispatch can depend on the task.
"""

from .alphabet import *
import z3


def obligations(G, F):
    first = [list(front(F[k] for k in e | {j})) for j, e in enumerate(G)]
    menus = [
        list(front(p for p, _ in joins(dict.fromkeys(P), F[j])))
        for j, P in enumerate(first)
    ]
    # Avoid storing the 8,400 squared transfer matrix.
    for i, N in enumerate(G):
        star = N | {i}
        trace = defaultdict(list)
        for j in sorted(star):
            for p in menus[j]:
                trace[p].append(j)
        for goal in front(trace):
            if any(covers(first[j], goal) for j in star):
                continue
            variants = set()
            for j in trace[goal]:
                bad = []
                for d in range(2, len(goal) + 1):
                    for w in combinations(range(len(goal)), d):
                        if any(all(q[k] >= goal[k] for k in w) for q in first[j]):
                            continue
                        colors = tuple(sorted({F[j][k] for k in w}))
                        if len(colors) < 2:
                            raise ValueError("impossible")
                        if not any(set(m).issubset(colors) for m in bad):
                            bad.append(colors)
                variants.add(tuple(sorted(bad)))
            yield i, goal, trace[goal], tuple(sorted(variants))


def generate(path):
    a, b, _ = seed(path)
    Z = bundles(a)
    systems = []
    for k, r in json.loads((ROOT / "alphabet.json").read_bytes()).items():
        x = Z[int(k)]
        V, _ = states(x, b)
        U = totals(V, b)
        F = []
        for i in r["worlds"]:
            top = 200 + pairs(Z[i], b)
            F.append([top - q - u for q, u in zip(totals(V, Z[i]), U)])
        F = list(zip(*F))
        G = graph(len(F), fibers(V, 3))
        targets = list(obligations(G, F))
        if len(targets) != sum(
            v for k, v in r["totals"].items() if k.startswith("symbols_")
        ):
            raise ValueError("unmatched")
        print(k, len(targets), len({q[-1] for q in targets}), flush=True)
        systems.append((k, G, F, targets))
    return systems


def search(constraints, n):
    symbols = sorted({v for C in constraints for D in C for block in D for v in block})
    tags = {j: z3.Int("v" + str(j)) for j in symbols}
    solver = z3.Solver()
    for i, v in enumerate(symbols):
        solver.add(tags[v] >= 0, tags[v] < min(i + 1, n))

    def accepts(row, code):
        return any(
            all(len({code[x] for x in block}) > 1 for block in variant)
            for variant in row
        )

    def clause(C):
        return z3.Or(
            [
                z3.And(
                    [z3.Or([tags[b] != tags[edge[0]] for b in edge[1:]]) for edge in D]
                )
                for D in C
            ]
        )

    cuts = []
    while True:
        status = solver.check()
        if status == z3.unsat:
            return None, cuts
        if status != z3.sat:
            raise ValueError("solver")
        model = solver.model()
        code = {j: model.eval(t).as_long() for j, t in tags.items()}
        missed = [k for k, r in enumerate(constraints) if not accepts(r, code)]
        if not missed:
            break
        cuts.append(len(missed))
        for j in missed:
            solver.add(clause(constraints[j]))
    # Lexicographic canonicalization for portable replay. Include even
    # constraints not visited while looking for a first feasible model.
    for r in constraints:
        solver.add(clause(r))
    for j in symbols:
        for c in range(n):
            if solver.check(tags[j] == c) == z3.sat:
                solver.add(tags[j] == c)
                code[j] = c
                break
        else:
            raise ValueError("completion")
    if not all(accepts(r, code) for r in constraints):
        raise ValueError("color")
    return code, cuts


def verify(G, F, j, goal, code):
    blocks = laws([code.get(x, 0) for x in F[j]])
    return all(
        any(all(F[k][v] >= goal[v] for v in group) for k in G[j] | {j})
        for group in blocks
    )


def run_codes(path):
    data = generate(path)
    # A graph edge is forced when every pivot needs the same two
    # readings to be distinguishable. Search cliques in this graph.
    case, _, _, rows = data[0]
    edges = {}
    for i, goal, _, patterns in rows:
        for w in sorted(set.intersection(*map(set, patterns))):
            if len(w) == 2:
                edges.setdefault(w, (i, goal))

    def grow(clique, pool):
        yield clique
        for j, u in enumerate(pool):
            yield from grow(clique + [u], [v for v in pool[j + 1 :] if (u, v) in edges])

    group = max(grow([], sorted(set(x for p in edges for x in p))), key=len)
    domains = json.loads((ROOT / "alphabet.json").read_bytes())[case]["worlds"]
    certificate = dict(
        case=int(case),
        worlds=domains,
        clique=group,
        lower=[[p, *edges[p]] for p in combinations(group, 2)],
    )
    put(ROOT / "separation.json", certificate)
    patterns = sorted({r[-1] for k, G, F, T in data for r in T})
    for n in range(1, 50):
        code, cuts = search(patterns, n)
        print(n, "cuts", cuts, flush=True)
        if code:
            break
    if not code:
        raise ValueError("no upper bound")
    if n != len(group):
        raise ValueError("missing sharp lower bound")
    report = {}
    for k, G, F, T in data:
        # Verify from the graph and raw scores, without the SAT constraints.
        solved = sum(
            any(verify(G, F, j, v, code) for j in pivots) for i, v, pivots, h in T
        )
        if solved != len(T):
            raise ValueError("decoder")
        report[k] = solved
    print(n, code, report, flush=True)
    put(
        ROOT / "codes.json",
        dict(classes=len(patterns), minimum=n, code=code, passed=report, default=0),
    )


if __name__ == "__main__":
    run_codes(Path(sys.argv[1]))
