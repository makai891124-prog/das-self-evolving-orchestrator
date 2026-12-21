"""Prospective replay. All search and selection have stopped before this file runs."""

from .synth import *
from ..option.bbob import choices
from ..batch_option import lookup
from ..reach import blind as source
import numpy as np

TABLES = {
    "bayesrules": dict(
        basketball=146,
        bike_users=534,
        coffee_ratings_small=636,
        spotify=350,
        bikes=500,
        weather_WU=200,
    ),
    "experimentr": dict(
        balcells=264, bruneau=123, easton=725, frijters=214, murrar=193, wrenlewis=102
    ),
}


def lock():
    if seal_hidden() != read(DIR / "hidden_lock.json"):
        raise ValueError("base")
    files = (
        list(BASE.glob("*.py"))
        + [BASE / (k + ".json") for k in ["history", "generation", "plans"]]
        + [BASE.parent / "option_contrasts.py", DIR / "hidden_lock.json"]
    )
    return {
        v.relative_to(BASE.parent)
        .as_posix(): sha256(v.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for v in files
    }


def catalogue():
    data = read(BASE / "plans.json")
    c = read(BASE / "history.json")
    other = data["False"]["winner"]
    mixed = data["True"]["winner"]
    selected = max([other, mixed], key=lambda x: x["validation"][0])
    variants = {
        "bare": other["plan"],
        "model": mixed["plan"],
        "chosen": selected["plan"],
    }
    for i, row in enumerate(data["True"]["history"]):
        variants["g" + str(i)] = row["plan"]
    # One-for-one transplant, preserving the remaining queries and order.
    for i, tag in enumerate(mixed["sources"]):
        if tag == "model":
            for j, alternative in enumerate(other["plan"]):
                e = mixed["plan"][:]
                e[i] = alternative
                variants["replace_%s_%s" % (i, j)] = e
    return variants, c


VAR, DIAG = catalogue()
OLD = {k: read(DIR / "redacted.json")[str(k)]["primary"] for k in (False, True)}


def targets(which):
    for name in [
        "original",
        "left",
        "right",
        "near",
        "far",
        "equal",
        "peer",
        "shift",
        "unconditional",
        *VAR,
    ]:
        yield name


def proposal(w, X, shift):
    if not shift:
        return point(w, X)
    # Translate the chart by 3, map back and clip in the original domain.
    return [
        max(-5.0, min(5.0, sum(k * (X[i][j] + 3) for i, k in w) / 8.0 - 3))
        for j in range(len(X[0]))
    ]


def solve(which, task, rev, off, design):
    pre, offsets, far = design
    task.reset()
    paid = [task.buy(x) for x in pre]
    start = [z[0] for z in paid]
    center = paid[start.index(min(start))][1]
    arms = task.arms(center, offsets, far)
    if rev:
        arms = arms[::-1]
    if which in ("left", "right", "near", "far", "equal"):
        a = {
            "left": 6,
            "right": 0,
            "equal": 3,
            "near": 0 if rev else 6,
            "far": 6 if rev else 0,
        }[which]
        for pts in (arms[0][:a], arms[1][: 6 - a]):
            for x in pts:
                paid.append(task.buy(x))
        return task.finish(paid), None, 0
    # Buy both first observations, even if a complete schedule is already known.
    state = [[0], [0]]
    best = [min(start)] * 2

    def take(h):
        p = task.buy(arms[h][len(state[h]) - 1])
        paid.append(p)
        best[h] = min(best[h], p[0])
        state[h].append(scaled(start, best[h]))

    for h in range(2):
        take(h)
    signal = key(features((0,) * 5, *state), OLD[True]["axes"])
    active = signal == DIAG["label"]
    p = OLD[off]
    if any(x < 5 for x in p["axes"]):
        raise ValueError("requires prior geometry")
    actually_new = 0
    if which == "unconditional" or (active and which in (*VAR, "shift")):
        X = [x for _, x in sorted(paid, key=lambda z: z[0])]
        old_points = set(tuple(x) for arm in arms for x in arm)
        for v in VAR.get(which, VAR["chosen"]):
            x = proposal(v, X, which == "shift")
            seen = old_points | {tuple(y) for _, y in paid}
            obs = task.buy(x)
            actually_new += tuple(obs[1]) not in seen
            paid.append(obs)
    elif active and which == "peer":
        for h, n in enumerate(DIAG["challenge"]):
            for _ in range(n):
                take(h)
    else:
        # Follow the fixed original. An initial long batch has already
        # paid its first purchase on each side.
        a, b = lookup(p, 0, 0, features((0,) * 5, [0], [0]))
        if min(a, b) < 1:
            raise ValueError("prefix mismatch")
        for h, n in enumerate([a - 1, b - 1]):
            for _ in range(n):
                take(h)
        while len(paid) < 18:
            i, j = [len(z) - 1 for z in state]
            a, b = lookup(p, i, j, features((0,) * 5, *state))
            for h, n in enumerate([a, b]):
                for _ in range(n):
                    take(h)
    return task.finish(paid), active, actually_new


class Black:
    def __init__(self, fid, d, ins):
        self.problem = ioh.get_problem(
            fid, dimension=d, instance=ins, problem_class=ioh.ProblemClass.BBOB
        )

    def reset(self):
        self.problem.reset()

    def buy(self, x):
        return self.problem(x), x

    def arms(self, center, offsets, far):
        return [
            [
                [max(-5.0, min(5.0, v + w)) for v, w in zip(center, delta)]
                for delta in offsets
            ],
            far,
        ]

    def finish(self, paid):
        if len(paid) != 18 or self.problem.state.evaluations != 18:
            raise ValueError("budget")
        best = min(z[0] for z in paid)
        if abs(best - self.problem.state.current_best.y) > 1e-6:
            raise ValueError("trace")
        return log1p(max(0.0, best - self.problem.optimum.y))


class Bits(Black):
    def __init__(self, fid, d, ins):
        self.d = d
        self.problem = ioh.get_problem(
            fid, dimension=d, instance=ins, problem_class=ioh.ProblemClass.PBO
        )

    def buy(self, x):
        bits = [int(z >= 0) for z in x]
        return -self.problem(bits), [5 if v else -5 for v in bits]

    def arms(self, center, offsets, far):
        def edit(z):
            i = max(range(self.d), key=lambda j: abs(z[j]))
            return [-x if k == i else x for k, x in enumerate(center)]

        return [
            [edit(delta) for delta in offsets],
            [[5 if z >= 0 else -5 for z in p] for p in far],
        ]

    def finish(self, paid):
        if len(paid) != 18 or self.problem.state.evaluations != 18:
            raise ValueError("budget")
        v = min(t[0] for t in paid)
        if abs(v + self.problem.state.current_best.y) > 1e-7:
            raise ValueError("bit trace")
        return v / self.d


class Table(Black):
    def __init__(self, data, sign):
        X, y = data
        self.X = 10 * (X - X.min(0)) / np.ptp(X, axis=0) - 5
        z = sign * y
        self.y = (z - z.min()) / np.ptp(z)

    def reset(self):
        self.used = set()

    def buy(self, x):
        dist = ((self.X - x) ** 2).sum(1)
        dist[list(self.used)] = np.inf
        n = int(np.argmin(dist))
        self.used.add(n)
        return float(self.y[n]), self.X[n].tolist()

    def finish(self, paid):
        if len(paid) != 18 or len(self.used) != 18:
            raise ValueError("table")
        return min(t[0] for t in paid)


def evaluate(task, off, design, rev):
    scores = {}
    event = None
    count = 0
    for name in targets(None):
        v, quiet, innov = solve(name, task, rev, off, design)
        if quiet is not None:
            if event is not None and event != quiet:
                raise ValueError("unpaired")
            event = quiet
        if name == "chosen":
            count = innov
        scores[name] = v
    if not event and any(
        scores[x] != scores["original"] for x in ("chosen", "model", "peer", "bare")
    ):
        raise ValueError("leak")
    if scores["peer"] != scores["equal"] and event:
        raise ValueError("schedule equivalence")
    return scores, event, count


def summary(rows):
    active = [r for r in rows if r[1]]

    def sums(group):
        if not group:
            return {}
        ref = [r[0]["original"] for r in group]
        return {
            k: dict(
                mean=round(mean(r[0][k] for r in group), 8),
                win=sum(r[0][k] < v - 1e-10 for r, v in zip(group, ref)),
                loss=sum(r[0][k] > v + 1e-10 for r, v in zip(group, ref)),
            )
            for k in rows[0][0]
        }

    return dict(
        n=len(rows),
        trigger=len(active),
        new_points=sum(x[2] for x in rows),
        all=sums(rows),
        acted=sums(active),
    )


def campaign(tag, cache):
    if lock() != read(BASE / "lock.json"):
        raise ValueError("unsealed")
    path = BASE / (tag + ".json")
    known = read(path) if path.exists() else {}
    sources = {}
    result = {}
    if tag == "bbob":
        indices = product(range(1, 25), (2, 10, 40), range(16, 26))
    elif tag == "bits":
        indices = product(range(1, 18), (30, 60), range(2, 12))
    elif tag == "tables":
        cache.mkdir(exist_ok=True, parents=True)
        data_by_name = {}
        for package, items in TABLES.items():
            with source.patch.dict(
                source.R, {k: (package, n, -1) for k, n in items.items()}
            ):
                for k in items:
                    try:
                        data, h, name = source.acquire(
                            k, cache, known.get("sources", {}).get(k, {}).get("sha")
                        )
                    except ValueError as ex:
                        if "not enough complete columns" not in str(ex):
                            raise
                        sources[k] = dict(
                            skip=str(ex),
                            sha=sha256((cache / (k + ".csv")).read_bytes()).hexdigest(),
                        )
                        continue
                    sources[k] = dict(sha=h, shape=data[0].shape, target=name)
                    data_by_name[k] = data
        indices = product(range(len(data_by_name)), (1, -1), range(10))
    else:
        raise ValueError("unknown")
    keys = list(indices)
    for off in (False, True):
        groups = defaultdict(list)
        orders = [[], []]
        for i, d, s in keys:
            if tag == "tables":
                name = list(data_by_name)[i]
                obj = Table(data_by_name[name], d)
                dim = obj.X.shape[1]
            else:
                name = str(i)
                obj = (Bits if tag == "bits" else Black)(i, d, s)
                dim = d
            design = choices(dim, 2700000 + i * 10000 + (d + 1) * 100 + s, off)
            for rev in (False, True):
                row = evaluate(obj, off, design, rev)
                groups[name].append(row)
                orders[rev].append(row)
        all_ = summary(orders[0] + orders[1])
        print(
            tag,
            off,
            all_["n"],
            all_["trigger"],
            {k: q["mean"] for k, q in all_["all"].items()},
            flush=True,
        )
        result[str(off)] = dict(
            overall=all_,
            orders=list(map(summary, orders)),
            units={k: summary(v) for k, v in groups.items()},
        )
    put(path, dict(sources=sources, result=result))


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(BASE / "lock.json", lock())
    else:
        campaign(sys.argv[1], Path(sys.argv[2]))
