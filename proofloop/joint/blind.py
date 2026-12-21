"""Two sealed panels. Never pass task identity, off-policy scores or another target's answers to the router."""

from .learn import *
from sklearn.datasets import load_wine

DOMAINS = TYPES + ("balance",)


@lru_cache(None)
def wine():
    data = load_wine().data
    return np.rint(
        1000 * (data - data.min(axis=0)) / (data.max(axis=0) - data.min(axis=0))
    ).astype(np.int64)


class Balance(Glyph):
    """Partition selected wine measurements into two groups of similar column totals."""

    def __init__(self, seed, n):
        self.d = n
        self.matrix = wine()[Random(seed).sample(range(len(wine())), n)]
        self.reset()

    def buy(self, q):
        self.n += 1
        z = np.where(np.asarray(q) >= 0, 1, -1)
        return int(np.abs(z @ self.matrix).sum()), (5 * z).tolist()

    def finish(self, paid):
        assert self.n == len(paid) == 18
        return min(y for y, x in paid) / self.d


def inputs39(tag, panel, off, flip):
    for i in range(dict(bits=25, bbob=24, cuts=8, digits=10, balance=10)[tag]):
        seed = 83900000 + panel * 1000000 + 100000 * DOMAINS.index(tag) + 1000 * i

        def make(c):
            ins = 7460 + panel * 10 + c
            if tag == "bits":
                return RT.Bits(i + 1, [25, 100][panel], ins)
            if tag == "bbob":
                return RT.Black(i + 1, [4, 7][panel], ins)
            if tag == "balance":
                return Balance(seed + c, [48, 72][panel])
            if tag == "digits":
                ids = np.flatnonzero(digits().target == i)
                return Glyph(ids[85 + 8 * panel + c])
            n = 48 + 6 * i
            graphs = [
                lambda: nx.random_geometric_graph(
                    n, 0.24 + panel * 0.04, seed=seed + c
                ),
                lambda: nx.random_regular_graph(3 + panel * 2, n, seed=seed + c),
                lambda: nx.connected_watts_strogatz_graph(
                    n, 8, 0.4 + panel * 0.1, seed=seed + c
                ),
                lambda: nx.dual_barabasi_albert_graph(n, 2, 6, 0.6, seed=seed + c),
            ]
            with override.object(nx, "extra39", graphs[i % 4], create=True):
                return RT.Cut("extra39", seed + c)

        # One distinct prior and four target instances, each with three matched restart designs.
        objects = [make(c) for c in range(5)]
        if flip:
            objects = [Mirror(x, True) for x in objects]

        def task(c, j):
            obj = objects[c]
            d = obj.d if tag != "bbob" else [4, 7][panel]
            design = v34.choices(d, seed + 100 * c + j, off)
            if flip:
                design = tuple([[-x for x in row] for row in block] for block in design)
            return tag, str(i), off, obj, design, bool(j % 2)

        yield i, task, seed


class Direct(Meter):
    def buy(self, q):
        self.logical += 1
        return self.obj.buy(q)


def query_meter(r, seq):
    def count(x):
        if hasattr(x, "problem"):
            return x.problem.state.evaluations
        return x.n

    assert count(r[3]) == seq


def inspect_next(space, r, start, answer, seed, main, t0):
    # Test the one-step menu after the first paid addition. Neither set is used in deployment.
    task = r[3]
    sets = []
    known = {x for y, x in start}
    y, x = answer
    known.add(x)
    assert len(known) == len(start) + 1
    baseline = min(view(start), y)
    oldplus = start + ((max(v for v, z in start) + 1, x),)
    fresh = start + (answer,)
    for state in (start, oldplus, fresh):
        opts = set()
        for rand in seeds(len(x), seed + 670000, 2):
            for i in range(len(space["moves"])):
                z = propose(generator(space, i), state, rand, t0 + 1, r[0])
                if z not in known:
                    opts.add(z)
        sets.append(opts)
    task.reset()
    values = {z: task.buy(list(z))[0] for z in sorted(set.union(*sets))}
    query_meter(r, len(values))

    def best(q):
        return min([baseline] + [values[z] for z in q])

    a, b, c = sets
    t = propose(main, start, seeds(len(x), seed, t0 + 1)[t0], t0, r[0])
    assert x == t
    return dict(
        opportunity=1,
        shadow=len(values),
        random_first=int(t != x),
        first_win=int(y < view(start) - 1e-9),
        new_points=len(c - a),
        removed=len(a - c),
        useful=int(best(c - a) < baseline - 1e-9),
        gain=diff(best(c), best(a)),
        information=diff(best(c), best(b)),
        info_new=len(c - b),
        joint=int(
            y < view(start) - 1e-9
            and best(c) < best(a) - 1e-9
            and best(c) < best(b) - 1e-9
        ),
        count_before=len(a),
        count_after=len(c),
    )


def choose(book, x, stages):
    n = len(arms(book))
    return [rank_vote(s["weights"], x, n) for s in stages]


def execute(f, p, rows, space, stages, model, seed):
    m = Meter(rows[0])
    ledger = []

    def take(r):
        assert r[3] is m.obj
        v37.serve(f, (*r[:3], m, *r[4:]), p, model)
        ledger.append(tuple((y, x) for x, y in m.seen.items()))

    for r in rows[:2]:
        take(r)
    x = features(space, ledger[1])
    picks = choose(space, x, stages)
    h, k = arms(space)[picks[-1]]
    if h == 3:
        take(rows[2])
    prefix = ledger[-1]
    assert len(prefix) == m.calls
    query_meter(rows[0], len(prefix))
    chosen, cost = extend(rows[0], prefix, generator(space, k), seed)
    query_meter(rows[0], cost["extra"])
    assert m.calls + cost["extra"] == 54
    # Complete the counterfactual third restart only after the chosen branch is finished.
    if h == 2:
        take(rows[2])
    return chosen, ledger, cost, picks


def trial(f, p, rows, space, stages, seed, bonus, check):
    r = rows[0]
    chosen, b, cost, picks = execute(f, p, rows, space, stages, fixed(), seed)
    actual = view(chosen)
    h, k = arms(space)[picks[-1]]
    fn = generator(space, k)
    if check:
        # Nonmemoized v37 replay, checking every path and the objective call counter.
        plain = base(f, p, rows, fixed(), True)
        assert plain == b
    scores = []
    for j, (limit, q) in enumerate(arms(space)):
        if j == picks[-1]:
            scores.append(actual)
        else:
            scores.append(view(extend(r, b[limit - 1], generator(space, q), seed)[0]))
    off = rank_vote(stages[-1]["blind"], {"bias": 1}, len(scores))
    refs = dict(v37=view(b[-1]), mute=scores[off], fixed2=scores[0], fixed3=scores[1])
    refs.update({f"arm{j}": v for j, v in enumerate(scores)})
    prefix = b[h - 1]
    # Every tail gets the same sequence of exogenous random vectors.
    for name, program, mode, perm, start in [
        ("frozen", fn, "frozen", None, prefix),
        ("scrambled", fn, "update", decode(space["counter"], "disprove"), prefix),
        ("random", "random", "update", None, prefix),
        ("local", "near", "update", None, prefix),
        ("cache_random", "random", "update", None, b[2]),
        ("cache_local", "near", "update", None, b[2]),
    ]:
        refs[name] = view(extend(r, start, program, seed, mode=mode, perm=perm)[0])
    # Bypass the archived v37 action router without adapting the v39 checkpoint.
    bare, bb, _, _ = execute(f, p, rows, space, stages, BASELINE, seed)
    refs["v31"] = view(bb[2])
    refs["without37"] = view(bare)
    for method in v34.RIVALS:
        v = []
        for x in rows if bonus is None else rows + [bonus]:
            q = Direct(x)
            v.append(v34.solve(method, q, x[5], x[2], x[4])[0])
            query_meter(x, 18)
        refs[method] = min(v)
    t0 = cost["first"]
    # Attribute follow-up options to the first genuine (nonfallback) generated query.
    witness = (
        inspect_next(
            space, r, chosen[: len(prefix) + t0], chosen[len(prefix) + t0], seed, fn, t0
        )
        if t0 >= 0 and t0 + 1 < cost["extra"]
        else {}
    )
    return dict(
        pick=picks[-1],
        h=h,
        cost=cost,
        cache3=54 - len(b[2]),
        next=witness,
        delta={name: diff(actual, y) for name, y in refs.items()},
        stage=[diff(scores[j], refs["v37"]) for j in picks],
        no37=diff(refs["without37"], refs["v31"]),
        oracle=diff(min(scores), refs["v37"]),
        upgrade=diff(actual, view(prefix)),
        won_unique=int(cost["winner"] == 1),
    )


def panel39(tag, batch, off, flip):
    f = policies()[0]
    space = read(ROOT / "space.json")
    stages = read(ROOT / "router.json")
    rows = []
    for i, task, seed in inputs39(tag, batch, off, flip):
        p = play(f, task(0, 0), None, 0, False)[0]
        for j in range(4):
            block = [task(j + 1, 11 + 5 * u + j) for u in range(3)]
            result = trial(
                f,
                p,
                block,
                space,
                stages,
                seed + 800 + j,
                task(j + 1, 26 + j) if j == (i + batch) % 4 else None,
                j == 0,
            )
            rows.append(dict(i=i, j=j, **result))
    return rows


def digest(rows):
    return sha256(
        json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def freeze():
    assert v38.seal() == read(HOME / "freeze.json")
    files = list(ROOT.glob("*.py")) + [
        ROOT / "plan.md",
        HOME / "freeze.json",
        HOME / "ceiling.json",
    ]
    files.extend(
        ROOT / (name + ".json")
        for name in (
            "advice",
            "costs",
            "programs",
            "cycles",
            "pivot",
            "revision",
            "space",
            "offspring",
            "router",
        )
    )
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run_panel(tag, batch):
    assert freeze() == read(ROOT / "freeze.json")
    log = {}
    for off in [False, True]:
        for flip in [False] if tag == "bbob" else [False, True]:
            key39 = f"{batch}_{int(off)}_{int(flip)}"
            rows = panel39(tag, batch, off, flip)
            log[key39] = rows
            print("JOINT39", tag, key39, digest(rows), flush=True)
    put(ROOT / (tag + str(batch) + ".json"), log)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT / "freeze.json", freeze())
    else:
        run_panel(sys.argv[1], int(sys.argv[2]))
