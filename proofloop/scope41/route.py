"""Find a single candidate observation whose reassignment falsifies prior routing decisions."""

from .train import *


@lru_cache(None)
def heads41():
    return read(HOME41 / "weights.json")


def turn41(X, j, t):
    q = perm41(lib41()["control"], len(X), t)
    return [x[:j] + [X[q[i]][j]] + x[j + 1 :] for i, x in enumerate(X)]


def use41(forest, rows):
    return best41(vote41(forest, rows))


def adversary(folder):
    records = []
    fields = list(range(10))
    counts = Counter()
    for step in range(1, 4):
        log = [Counter() for j in fields]
        forest = heads41()["full"][:step]
        for case in logs(folder, step):
            for X, Y in case["rows"]:
                k = use41(forest, [inputs41(x) for x in X])
                counts["states"] += 1
                counts["positive"] += int(Y[k] > Y[0])
                for j in fields:
                    # A deliberately broken association, not a physically realized observation.
                    mixed = turn41(X, j, X[0][10])
                    m = use41(forest, [inputs41(x) for x in mixed])
                    log[j].update(
                        changed=int(m != k), loss=int(Y[k] > Y[m]), win=int(Y[k] < Y[m])
                    )
        records.append(log)
        print(step, [z["loss"] - z["win"] for z in log], flush=True)
    chosen = max(
        fields, key=lambda j: sum(log[j]["loss"] - log[j]["win"] for log in records)
    )
    put(HOME41 / "attack.json", dict(column=chosen, blocks=records, total=counts))


@lru_cache(None)
def target41():
    return read(HOME41 / "attack.json")["column"]


class Route41:
    def __init__(self, tape):
        self.tape = tape
        self.cache = {}
        self.trace = []

    def choose(self, a, t, opts):
        good = choices41(self.tape, a, t, opts)
        if not good:
            return self.tape.default
        if self.mode == "first" or len(good) == 1:
            return good[0]
        if self.mode == "random":
            return good[Random(self.tape.seed + 220071 + t).randrange(len(good))]
        if self.mode == "mask":
            ranks = order([y for y, x in a])
            features = [
                [0] * 10
                + [
                    t,
                    int(all(abs(z) == 5 for z in min(a, key=lambda p: p[0])[1])),
                    k,
                    int(round(ranks[-1] / max(1, max(ranks)) * 100)),
                    ranks.count(0),
                    self.tape.d,
                ]
                for k in good
            ]
            return good[use41(heads41()["mask"], features)]
        # Only share deterministic computations between identical observed histories of a single task.
        key41 = (tuple(a[len(self.tape.start) :]), self.mode == "static")
        if key41 not in self.cache:
            X = sense(self.tape.start if self.mode == "static" else a, opts, good, t)
            self.cache[key41] = X
        X = self.cache[key41]
        if self.mode == "attack":
            X = turn41(X, target41(), t)
        mat = [inputs41(x) for x in X]
        model = heads41()["base" if self.mode == "base" else "full"][: self.stage]
        k = use41(model, mat)
        if self.mode == "shuffle":
            k = perm41(lib41()["control"], len(good), t)[k]
        return good[k]

    def solve(self, mode="full", stage=4):
        self.mode = mode
        self.stage = stage
        if mode == "commit":
            a = self.tape.start
            seen = {x for _, x in a}
            opts = [z if z not in seen else None for z in self.tape.menu(a, 0)]
            fixed41 = self.choose(a, 0, opts)
            return self.tape.paid(fixed41, save=True)
        return self.tape.paid(self.choose, save=True)


def settle(tag):
    groups = defaultdict(Counter)
    samples = []
    for batch, off in product([0, 1], [False, True]):
        for idx, tape, obs in old_cases(tag, batch, off):
            if obs["delta"]["local"] >= 0:
                continue
            key = {1: "beat", 0: "tie", -1: "lose"}[obs["oracle"]]
            ref = view(extend(tape.row, tape.start, "near", tape.seed)[0])
            router = Route41(tape)
            score = {}
            for name in ("full", "first", "mask", "attack", "commit"):
                hist, steps = router.solve(name)
                score[name] = diff(view(hist), ref)
                groups[key][name + "_" + str(score[name])] += 1
            samples.append([idx, key, score])
    return dict(groups=groups, rows=samples)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        adversary(Path(sys.argv[1]))
    else:
        with ProcessPoolExecutor(max_workers=5) as pool:
            results = list(pool.map(settle, AREAS))
        by = {}
        for r in results:
            for k, v in r["groups"].items():
                by.setdefault(k, Counter()).update(v)
        print(by)
        put(
            HOME41 / "settle.json",
            dict(by=by, rows=[x for d in results for x in d["rows"]]),
        )
