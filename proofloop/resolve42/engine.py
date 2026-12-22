"""Four continuation laws over exactly the frozen seven v40 generators."""

from .advice import *
import os

LAWS = ("rank", "stable", "commit", "predict")
FIELD = (
    "corner",
    "unique",
    "prior_best",
    "recent_best",
    "recent_wins",
    "top_gap",
    "iqr",
    "tail_spread",
    "step_scale",
    "point_spread",
    "distance_best",
    "incumbent_hit",
    "rank_gap",
    "stable_gap",
    "agreement",
    "options",
    "improved",
    "age",
    "dispersion",
    "top_ties",
    "distance_ratio",
    "recent_change",
    "roughness",
    "repeated_winner",
)


def raw_fit(a, points):
    # Estimate real loss using centered linear and quadratic ridge kernels.
    # Select smoothness by leave-one-out residuals on the paid prefix alone.
    x = np.asarray([z for y, z in a], float) / 5
    q = np.asarray(points, float) / 5
    y = np.array([y for y, z in a], float)
    r = max(float(np.ptp(y)), 1e-12)
    y = (y - y.mean()) / r
    g = (x @ x.T) / x.shape[1]
    h = (q @ x.T) / x.shape[1]
    best = None
    for weight, noise in [(0.0, 0.002), (0.6, 0.025)]:
        k = g + weight * g * g
        p = h + weight * h * h
        center = k.mean(axis=0)
        k = k - center - center[:, None] + center.mean()
        p = p - center - p.mean(axis=1)[:, None] + center.mean()
        inv = np.linalg.inv(k + np.eye(len(g)) * noise)
        co = inv @ y
        err = np.mean((co / np.maximum(1e-8, inv.diagonal() - 1 / len(x) / noise)) ** 2)
        if best is None or round(float(err), 6) < best[0]:
            best = (round(float(err), 6), np.round(p @ co, 6))
    return int(np.argmin(best[1]))


def features(a, mat, cost, scores, start):
    x = np.array([z for y, z in a], float)
    y = np.array([y for y, z in a], float)
    n = len(a)
    b = int(np.argmin(y))
    v = np.sort(y)
    width = max(1e-12, float(v[-1] - v[0]))
    y = (y - v[0]) / width
    v = np.sort(y)
    z = np.round(y, 7)
    dif = np.abs(np.diff(y))
    d = np.linalg.norm(x - x[b], axis=1) / (10 * np.sqrt(x.shape[1]))
    w = np.linalg.norm(np.diff(x, axis=0), axis=1) / (10 * np.sqrt(x.shape[1]))

    def gap(u):
        return (sorted(u)[1] - min(u)) / max(1, max(u) - min(u)) if len(u) > 1 else 0

    f = [
        np.all(abs(x) == 5),
        len(set(z)) / n,
        b / n,
        np.min(y[-6:]),
        sum(y[i] < np.min(y[:i]) - 1e-9 for i in range(n - 6, n)) / 6,
        v[1],
        v[3 * n // 4] - v[n // 4],
        np.ptp(y[-6:]),
        np.median(dif),
        np.mean(d),
        np.median(d[-5:]),
        np.sum(z == 0) / n,
        gap(cost),
        gap([-s for s in scores]),
        int(np.argmin(cost) == np.argmax(scores)),
        len(mat) / 7,
        np.min(y[:start]),
        (n - 1 - b) / n,
        np.std(y),
        sum(t == v[0] for t in v) / n,
        np.min(w) / max(1e-8, np.mean(w)),
        y[-1] - y[-2],
        np.mean(dif) / max(1e-8, np.mean(w)),
        np.sum(z[-6:] == 0) / 6,
    ]
    assert len(f) == len(FIELD)
    return np.rint(np.round(np.clip(f, -30, 30), 6) * 100).astype(int).tolist()


class Arena:
    def __init__(self, tape):
        self.t = tape
        self.half = len(tape.vectors) // 2
        self.size = len(tape.start)
        assert self.half >= 1
        self.memo = {}
        self.calc = {}
        self.views = {}
        self.fixed = None
        self.meter = 0

    def action(self, law, a, t, opts):
        key42 = tuple(a[self.size :])
        if law == 2 and self.fixed is not None:
            return self.fixed
        if key42 not in self.memo:
            good = choices41(self.t, a, t, opts)
            vals = good or [self.t.default]
            self.memo[key42] = (good, vals)
        good, vals = self.memo[key42]
        if law == 3 and t not in [0, self.half]:
            if len(good) <= 1:
                return vals[0]
        elif key42 not in self.views:
            # No additional objective call. Even a full duplicate menu has a well-defined state.
            if good:
                mat = sense(a, opts, good, t)
                cost = [m[3] for m in mat]
                scores = vote41(guard()["stable"], mat)
            else:
                mat, cost, scores = [], [0], [0]
            r = vals[int(np.argmin(cost))]
            s = vals[best41(scores)]
            if t == 0:
                if self.fixed is not None:
                    assert self.fixed == s
                self.fixed = s
            phi = (
                features(a, mat, cost, scores, self.size)
                if t in (0, self.half)
                else None
            )
            self.views[key42] = (r, s, self.fixed, phi)
        if law == 3:
            if key42 not in self.calc:
                self.calc[key42] = (
                    vals[raw_fit(a, [opts[i] for i in good])]
                    if len(good) > 1
                    else vals[0]
                )
            return self.calc[key42]
        return self.views[key42][law]

    def run(self, first, second, trace=False):
        # first/second are either laws or learned functions of the current paid archive.
        laws = []
        states = []
        effects = Counter()

        def select(a, t, opts):
            if t in (0, self.half):
                self.action(0, a, t, opts)
                f = self.views[tuple(a[self.size :])][-1]
                states.append(f)
                rule = first if t == 0 else second
                laws.append(rule(f, tuple(laws)) if callable(rule) else rule)
            k = self.action(laws[-1], a, t, opts)
            if trace:
                old = opts[self.fixed]
                if old is None:
                    effects["blocked"] += 1
                elif opts[k] == old:
                    effects["preserve"] += 1
                    effects["alias"] += int(k != self.fixed)
                else:
                    effects["depart"] += 1
                effects["fallback"] += int(opts[k] is None)
            return k

        hist, steps = self.t.paid(select, save=trace)
        self.meter += len(hist) - self.size
        return view(hist), states, laws, [k for k, _, _ in steps], dict(effects)


def past(tag, b):
    f = policies()[0]
    original = read(HOME41 / (tag + str(b) + ".json"))
    forecasts = read(SRC / "challenge41.json")["forecast"]["native"]["paired"][tag]
    result = []
    for off in range(2):
        batch = original[f"{b}_{off}_0"]
        for i, task, s in fresh(tag, b, bool(off), False):
            p = play(f, task(0, 0), None, 0, False)[0]
            for j in range(4):
                row = batch[4 * i + j]
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                a = base(f, p, trip, fixed())[1]
                arena = Arena(Tape(trip[0], a, s + 800 + j))
                grid = {}
                second = []
                for x in range(4):
                    for y in range(4):
                        z, states, laws, moves, _ = arena.run(x, y, x == y == 1)
                        if x == y == 1:
                            assert moves == row["moves"]
                        if x == y:
                            second.append(states[1])
                        grid[x, y] = z
                assert diff(grid[1, 1], grid[2, 2]) == row["delta"]["commit"]
                assert (
                    diff(grid[1, 1], grid[0, 0])
                    == forecasts[(2 * b + off) * len(batch) + 4 * i + j]
                )
                order42 = [
                    [sum(diff(z, grid[x, y]) for z in grid.values()) for y in range(4)]
                    for x in range(4)
                ]
                table = [
                    [sum(diff(grid[x, y], z) for z in grid.values()) for y in range(4)]
                    for x in range(4)
                ]
                assert all(table[x][y] == -order42[x][y] for x, y in grid)
                result.append(
                    dict(
                        idx=[tag, b, off, i, j],
                        init=states[0],
                        mid=second,
                        table=table,
                        calls=arena.meter,
                        prior=[row["commit"], row["recover"]],
                    )
                )
    print(tag, b, len(result), sum(r["calls"] for r in result), flush=True)
    return result


def build(folder):
    folder.mkdir(exist_ok=True, parents=True)
    assert seal41() == read(HOME41 / "seal.json")
    assert review41() == read(SRC / "review41.json")
    jobs = [(t, b) for t in SIZES41 for b in [0, 1]]
    with ProcessPoolExecutor(max_workers=min(os.cpu_count() or 2, 10)) as pool:
        fs = [pool.submit(past, *spec) for spec in jobs]
        data = [r for f in fs for r in f.result()]
    assert len(data) == 1360 and sum(r["prior"] == [1, -1] for r in data) == 82
    put(folder / "grid.json", data)
    put(
        HOME / "source.json",
        dict(
            sha=digest(data),
            n=len(data),
            queries=sum(r["calls"] for r in data),
            cells=16 * len(data),
        ),
    )


if __name__ == "__main__":
    build(Path(sys.argv[1]))
