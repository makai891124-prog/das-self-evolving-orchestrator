"""Fresh external objectives, fixed references and matched call ledgers."""

from .branches import *

SIZES41 = dict(bits=25, bbob=24, cuts=8, digits=10, iris=10, independent=8)


class Independent(Glyph):
    def __init__(self, n, seed, k):
        self.d = n
        g = nx.random_regular_graph(3 + k, n, seed=seed)
        self.edges = list(g.edges)
        self.reset()

    def buy(self, q):
        self.n += 1
        z = [5 if x >= 0 else -5 for x in q]
        violated = sum(z[i] > 0 and z[j] > 0 for i, j in self.edges)
        return violated * (self.d + 1) + z.count(-5), z

    def finish(self, paid):
        assert len(paid) == self.n == 18
        return min(v for v, x in paid) / self.d


def fresh(tag, b, off, flip):
    for i in range(SIZES41[tag]):
        s = 139000000 + 1000000 * b + 100000 * list(SIZES41).index(tag) + i * 1000
        dim = [3, 10][b]

        def make(c):
            ins = 11860 + b * 20 + c
            if tag == "bits":
                return RT.Bits(i + 1, [49, 121][b], ins)
            if tag == "bbob":
                return RT.Black(i + 1, dim, ins)
            if tag == "digits":
                return Glyph(np.flatnonzero(digits().target == i)[140 + 7 * b + c])
            if tag == "iris":
                return Cover([48, 78][b], 4 + i, s + c)
            n = 46 + 6 * i + 8 * b
            if tag == "independent":
                return Independent(n, s + c, i)
            choices = [
                lambda: nx.random_geometric_graph(n, 0.25, seed=s + c),
                lambda: nx.connected_watts_strogatz_graph(n, 6, 0.3, seed=s + c),
                lambda: nx.dual_barabasi_albert_graph(n, 3, 5, 0.65, seed=s + c),
                lambda: nx.fast_gnp_random_graph(n, 0.15, seed=s + c),
            ]
            with override.object(nx, "g41", choices[i % 4], create=True):
                return RT.Cut("g41", s + c)

        targets = [make(c) for c in range(5)]
        if flip:
            targets = [Mirror(x, True) for x in targets]

        def task(c, j):
            obj = targets[c]
            d = dim if tag == "bbob" else obj.d
            query = v34.choices(d, s + 100 * c + j, off)
            if flip:
                query = tuple([[-v for v in x] for x in m] for m in query)
            return tag, str(i), off, obj, query, bool(j % 2)

        yield i, task, s


@lru_cache(None)
def older41():
    return read(HOME40 / "router.json")[-1]["weights"]


def judge41(f, p, trip, bonus, seed, verify):
    r = trip[0]
    start = base(f, p, trip[:2], fixed())[1]
    query_meter(r, len(start))
    tape = Tape(r, start, seed)
    control = Controller(tape)
    paid, steps = control.solve("selected")
    value = view(paid)
    # Only now fork the archive for audits. Cached features always require identical paid histories.
    refs = {}
    methods = [
        "full",
        "base",
        "mask",
        "first",
        "random",
        "commit",
        "attack",
        "shuffle",
        "static",
    ]
    for mode in methods:
        alt, trace = control.solve(mode)
        refs[mode] = view(alt)
    stages = [view(control.solve("selected", h)[0]) for h in range(1, 4)] + [value]
    outcomes = [view(tape.paid(k, check=verify and k == 0)[0]) for k in range(7)]
    if verify:
        assert (
            view(rollout(r, start, lex()[tape.default], seed)[0])
            == outcomes[tape.default]
        )
    old = rank_vote(older41(), extract(start), len(outcomes))
    refs.update(
        v40=outcomes[old],
        simple=outcomes[tape.default],
        best=min(outcomes),
        local=view(extend(r, start, "near", seed)[0]),
        retry=retry(r, start, seed),
        uniform=view(extend(r, start, "random", seed)[0]),
    )
    priors = base(f, p, trip, fixed())
    assert priors[1] == start
    refs["v37"] = view(priors[2])
    cold = base(f, p, trip, BASELINE)
    bare = Tape(r, cold[1], seed)
    refs["v31"] = view(cold[2])
    refs["bare"] = view(Controller(bare).solve("selected")[0])
    base_bare = view(bare.paid(bare.default)[0])
    for method in ("original", "equal", "near"):
        values = []
        for row in trip + ([bonus] if bonus else []):
            run = Direct(row)
            values.append(v34.solve(method, run, row[5], row[2], row[4])[0])
            query_meter(row, 18)
        refs[method] = min(values)
    log = [s[0] for s in steps]
    gap = diff(refs["best"], refs["local"])
    return dict(
        prefix=len(start),
        calls=len(steps),
        fallback=sum(s[1] for s in steps),
        moves=log,
        changed=sum(k != tape.default for k in log),
        switches=sum(x != y for x, y in zip(log, log[1:])),
        wins=sum(s[2] and not s[1] for s in steps),
        hit=sum(k != tape.default and not rep and win for k, rep, win in steps),
        orient=tape.default,
        delta={k: diff(value, v) for k, v in refs.items()},
        stages=[diff(y, refs["simple"]) for y in stages],
        withdraw=diff(refs["bare"], base_bare),
        local40=diff(refs["v40"], refs["local"]),
        upper=gap,
        commit=diff(refs["commit"], refs["local"]),
        recover=diff(value, refs["local"]),
        best_fixed=[i for i, v in enumerate(outcomes) if diff(v, refs["best"]) == 0],
    )


def seal41():
    assert last.freeze40() == read(HOME40 / "seal.json")
    source = list(HOME41.glob("*.py")) + [
        HOME41 / "plan.md",
        HOME40 / "seal.json",
        HOME40 / "remote.json",
        SRC / "review40.json",
    ]
    for tag in AREAS:
        source.extend(HOME40 / (tag + str(b) + ".json") for b in (0, 1))
    for k in (
        "diagnosis",
        "losses",
        "advice",
        "meter",
        "sources",
        "feedback",
        "lib",
        "weights",
        "attack",
        "guard",
        "settle",
        "resolution",
    ):
        source.append(HOME41 / (k + ".json"))
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(source)
    }


def run41(tag, b):
    assert seal41() == read(HOME41 / "seal.json")
    f = policies()[0]
    out = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            key41 = f"{b}_{int(off)}_{int(flip)}"
            rows = []
            for i, task, s in fresh(tag, b, off, flip):
                p = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(3)]
                    bonus = task(j + 1, 26 + j) if j == (i + b) % 4 else None
                    rows.append(
                        dict(
                            i=i, j=j, **judge41(f, p, trip, bonus, s + 800 + j, j == 0)
                        )
                    )
            out[key41] = rows
            print("SCOPE41", tag, key41, digest(rows), flush=True)
    put(HOME41 / (tag + str(b) + ".json"), out)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with ProcessPoolExecutor(max_workers=6) as pool:
            jobs = [pool.submit(run41, t, b) for t in SIZES41 for b in (0, 1)]
            for x in jobs:
                x.result()
    elif sys.argv[1] == "seal":
        put(HOME41 / "seal.json", seal41())
    else:
        run41(sys.argv[1], int(sys.argv[2]))
