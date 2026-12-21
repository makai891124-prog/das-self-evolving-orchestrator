"""Protocol fixed before acquiring new rows or evaluating test tasks."""

from .induce import *
from horizon10.options import advance, get_score, depth, front, laws
from hashlib import sha256


PANELS = {
    "agridat": {
        "alwan.lamb": 340,
        "ars.earlywhitecorn96": 540,
        "australia.soybean": 464,
        "beckett.maize.uniformity": 83,
    },
    "AER": dict(
        CigarettesSW=96, Electricity1970=158, EquationCitations=649, HousePrices=546
    ),
    "Stat2Data": dict(
        Backpack=100, FlightResponse=464, FruitFlies=125, GrinnellHouses=929
    ),
}


def freeze():
    paths = (
        list(HOME28.glob("*.py"))
        + [
            HOME28 / (k + ".json")
            for k in ("responses", "learning", "operators", "restart", "induced")
        ]
        + ancestors()
        + [MATH / "options.py", MATH / "bridges.py", MATH / "bridges.json"]
    )
    return {
        p.relative_to(HOME28.parents[1])
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(paths)
    }


def check():
    if read(HOME28 / "freeze.json") != freeze():
        raise ValueError("not sealed")


def do(task, design, rev, engine, mode):
    paid, _ = start(task, design, rev)
    memory = []
    path = []
    bank = engine["operators"]["programs"]
    for r in engine["rules"]:
        allq = propose_ops(bank, paid[:14] if mode == "no_feedback" else paid)
        feat = measure(paid, allq)
        context = feat + memory
        if len(context) != r["width"]:
            raise ValueError("shape")
        j = r["static"] if mode == "static" else decide(r, context)
        if mode == "no_state":
            j = decide(r, feat + [0] * len(memory))
        path.append(j)
        memory += feat
        paid.append(task.buy(allq[j]))
    return task.finish(paid), path, [x for y, x in paid[14:]]


def groups(obj, xy, off):
    if obj == "tables":
        for i, (name, m) in enumerate(xy.items()):
            for s, d in product(range(2), [1, -1]):
                yield name, Table(m, d), choices(
                    m[0].shape[1], 2830000 + i * 100 + 10 * s + d, off
                )
    else:
        cls, n, dims, first = (
            (Black, 24, [6, 16], 31) if obj == "bbob" else (Bits, 17, [50, 80], 17)
        )
        for i, d, s in product(range(1, n + 1), dims, range(first, first + 3)):
            yield str(i), cls(i, d, s), choices(d, 2850000 + i * 1000 + 10 * d + s, off)


def meanrow(g):
    keys = list(g[0])

    def pair(k):
        d = [r["learned"] - r[k] for r in g]
        return [sum(x < -1e-9 for x in d), sum(x > 1e-9 for x in d)]

    return dict(
        n=len(g),
        mean={k: round(mean(r[k] for r in g), 8) for k in keys},
        new_vs={k: pair(k) for k in keys},
    )


def campaign28(tag, cache):
    check()
    D = HOME28 / (tag + ".json")
    if tag == "tables":
        meta, xy = tables(cache, PANELS, read(D)["sources"] if D.exists() else {})
    else:
        meta, xy = {}, {}
    engine = read(HOME28 / "induced.json")
    book = {**read(HOME28 / "responses.json"), **read(HOME28 / "restart.json")}
    sel = read(HOME28 / "operators.json")["selected"]
    single = book[sel]["text"]
    data = dict(sources=meta)
    for off in (False, True):
        record = defaultdict(list)
        paths = Counter()
        effects = Counter()
        for name, task, d in groups(tag, xy, off):
            for rev in [False, True]:
                q = {k: solve(k, task, rev, off, d)[0] for k in CONTROL}
                for mode in ["live", "clear"]:
                    val, err, tr = play(task, d, rev, single, mode)
                    effects["fallback_" + mode] += int(bool(err))
                    q["model_only_" + mode] = val
                for mode in ["learned", "static", "no_feedback", "no_state"]:
                    value, p, points = do(task, d, rev, engine, mode)
                    if mode == "learned":
                        path = p
                        trajectory = points
                        paths[str(tuple(path))] += 1
                    effects[mode + "_changed_program"] += int(p != path)
                    effects[mode + "_changed_points"] += int(points != trajectory)
                    q[mode] = value
                record[name].append(q)
        allrows = sum(record.values(), [])
        unit = {k: meanrow(v) for k, v in record.items()}
        data[str(off)] = dict(
            total=meanrow(allrows), units=unit, effects=effects, paths=paths
        )
        print(
            tag, off, len(allrows), data[str(off)]["total"]["mean"], effects, flush=True
        )
    put(D, data)
    return xy


def verify_two(G, S, i):
    # Enumerate every branch combination without using previous fronts or a dominance test.
    plain = set()
    adapt = set()
    for j in G[i] | {i}:
        end = G[j] | {j}
        plain.update(S[h] for h in end)
        keys = sorted(set(S[j]))
        for leaves in product(sorted(end), repeat=len(keys)):
            path = dict(zip(keys, leaves))
            adapt.add(tuple(S[path[z]][a] for a, z in enumerate(S[j])))
    return plain, adapt


def direct(A, B):
    # Reference enumerates all target tuples in the discrete coordinate alphabets.
    domains = [sorted(set(c)) for c in zip(*(list(A) + list(B)))]
    count = 0

    def ok(P, t):
        return any(all(x >= y for x, y in zip(p, t)) for p in P)

    for t in product(*domains):
        count += ok(B, t) and not ok(A, t)
    return count


def margins(G, S, ids, src):
    base = [{v: None} for v in S]
    first = advance(G, S, base, False)
    fixed = advance(G, S, first, False)
    observed = advance(G, S, first, True)
    masked = advance(G, [tuple(0 for _ in v) for v in S], first, True)
    if [set(g) for g in masked] != [set(g) for g in fixed]:
        raise ValueError("withdrawal")
    results = Counter()
    witness = None
    for i in ids:
        A, B = map(list, (fixed[i], observed[i]))
        naive, branch = verify_two(G, S, i)
        if set(front(naive)) != set(A) or set(front(branch)) != set(B):
            raise ValueError("brute")
        for p, tree in observed[i].items():
            h, children = tree
            if h not in G[i] | {i}:
                raise ValueError("move")
            for a in range(len(p)):
                if p[a] != get_score(dict(children)[S[h][a]], S, a, False, G, h):
                    raise ValueError("receipt")
        truth = direct(A, B)
        results["states"] += 1
        results["gain"] += int(bool(truth))
        results["smaller_regret"] += int(depth(B) < depth(A))
        if depth(B) < depth(A) and not truth:
            raise ValueError("containment")
        if not witness and truth and depth(A) == depth(B):
            witness = dict(i=i, old=A, after=B, grid_additions=truth)
        # Both directions, plus redundant plans, reordered menus and removed feedback.
        for L, R in [(A, B), (B, A), (A, A[::-1]), (A + A[:1], B + B[:1])]:
            expected = direct(L, R) > 0
            predicted = bool(
                machine(sensor(src), [list(v) for v in L], [list(v) for v in R])
            )
            results["positive"] += int(expected)
            results["checks"] += 1
            results["errors"] += int(predicted != expected)
    return dict(stats=results, witness=witness)


def graph_study(xy):
    src = read(HOME28 / "induced.json")["metric"]["program"]
    report = {}
    for key, (X, y) in xy.items():
        Z = np.column_stack([X, y])
        normalized = (Z - Z.min(0)) / np.ptp(Z, axis=0)
        # Sample the first 32 rows. Columns defining neighbours are disjoint
        # from possible scoring columns. No restoration of withheld test state.
        for width in [2, 3, 4]:
            if Z.shape[1] <= width:
                continue
            V = normalized[:32, :-width]
            G = []
            for i, x in enumerate(V):
                dist = ((V - x) ** 2).sum(1)
                G.append(
                    set(
                        int(j)
                        for j in sorted(range(len(V)), key=lambda k: (dist[k], k))
                        if j != i
                    )
                )
                G[-1] = set(sorted(G[-1], key=lambda j: (dist[j], j))[:3])
            S = [tuple(round(y * 6) for y in x) for x in normalized[:32, -width:]]
            row = margins(G, S, range(len(S)), src)
            report[str((key, width))] = row
            print(key, width, row["stats"], flush=True)
    put(HOME28 / "menus.json", report)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HOME28 / "freeze.json", freeze())
    elif sys.argv[1] in ["bbob", "bits", "tables"]:
        xy = campaign28(sys.argv[1], Path(sys.argv[2]))
        if xy:
            graph_study(xy)
    else:
        raise ValueError("phase")
