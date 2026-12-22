"""Grow distinctions, then challenge each use on a subsequent untouched group."""

from .route import *
from copy import deepcopy


def tables():
    idx = read(HERE / "index.json")
    for i in range(2):
        rows = read(HERE / f"data{i}.json")
        ptr = 0
        for z in idx:
            if not z["name"].startswith("s" + str(i)):
                continue
            part = rows[ptr : ptr + z["n"]]
            assert digest(part) == z["sha"]
            yield from part
            ptr += len(part)
        assert len(rows) == ptr


def block(idx):
    stage, t, k, i, j, arm = idx
    # Pair domains in each stage. No alternate start, mirror or tool arm is held apart from its source.
    return stage * 5 + list(audit.SIZES).index(t) % 5


class Corpus:
    def __init__(self):
        self.ids = []
        start = []
        x = []
        nxt = []
        upper = []
        for r in tables():
            self.ids.append(r["id"])
            base = len(x)
            start.append(base)
            end = base + len(r["nodes"])
            for obs, edges in r["nodes"]:
                x.append(fields(r["r"], r["law"], obs))
                nxt.append([base + u if u >= 0 else end - 1 - u for u in edges])
                upper.append(None)
            for y in r["val"]:
                upper.append(y)
                nxt.append(None)
                x.append(None)
            for j in reversed(range(base, end)):
                upper[j] = max(upper[k] for k in nxt[j])
        self.root = np.array(start, dtype=np.int32)
        self.top = np.array(upper, dtype=np.int32)
        self.X = np.array(
            [z if z is not None else [0] * len(x[0]) for z in x], dtype=np.int16
        )
        self.edge = np.array([z or [-1] * 4 for z in nxt], dtype=np.int32)
        self.dom = np.array([list(audit.SIZES).index(z[1]) for z in self.ids])
        self.block = np.array([block(z) for z in self.ids])
        self.panel = np.array(
            [2 * int(z[2][-1]) + int(z[-1] != "main") for z in self.ids]
        )
        self.width = len(self.X[0])

    def advance(self, at, t, model):
        a = np.zeros_like(at)
        for h, j, u, side, m in model:
            if h == t:
                a[(self.X[at, j] > u) == side] = m
        return self.edge[at, a], a

    def path(self, ids, model):
        at = self.root[ids]
        states = [at]
        seq = []
        for t in range(5):
            at, a = self.advance(at, t, model)
            seq.append(a)
            states.append(at)
        return states, np.stack(seq, axis=1)

    def measure(self, ids, model):
        states, seq = self.path(ids, model)

        def count(k, op):
            return int(np.sum(self.top[states[k]] == op))

        return dict(
            n=len(ids),
            result=[count(-1, 1), count(-1, -1), count(-1, 0)],
            retained=[count(i, 1) for i in range(6)],
            locked=[count(i, -1) for i in range(6)],
            changed=int(np.sum(np.any(seq != 0, axis=1))),
        )

    def treatment(self, states, model, t, mode):
        branches = self.edge[states[t]]
        hi = self.top[branches]
        if mode == "reach":
            scores = (hi == 1).astype(int)
        elif mode == "ceiling":
            scores = hi
        else:
            for u in range(t + 1, 5):
                branches = self.advance(branches.flatten(), u, model)[0].reshape(-1, 4)
            scores = self.top[branches]
        return scores


def gain_key(x):
    return x["result"][0] - x["result"][1]


def breaks(A, y, units, robust):
    # Each candidate is compared to the unchanged continuation, including ties and injuries.
    order = np.argsort(A, axis=0, kind="stable")
    xs = np.take_along_axis(A, order, axis=0)
    valid = np.vstack((xs[:-1] != xs[1:], np.ones((1, xs.shape[1]), bool)))

    def sums(y):
        q = np.cumsum(y[order], axis=0, dtype=np.int32)
        return np.stack([q, q[-1] - q])

    gain = sums(y)
    guaranteed = gain.copy()
    if robust:
        for group in np.unique(units):
            guaranteed = np.minimum(
                guaranteed, gain - sums(y * (units == group)[:, None])
            )
    score = (gain.astype(np.int64) + (4 * len(y) + 1) * guaranteed) if robust else gain
    score = np.where(valid[None, :, :, None], score.astype(np.int64), -(10**12))
    s, i, j, m = np.unravel_index(score.argmax(), score.shape)
    return (int(guaranteed[s, i, j, m]), int(gain[s, i, j, m])), [
        int(j),
        int(xs[i, j]),
        int(s),
        int(m),
    ]


def refine(db, ids, model, mode, robust=True, limit=None):
    states, path = db.path(ids, model)
    best = (0, 0)
    candidate = None
    for t in range(1) if mode in ("reach", "ceiling") else range(5):
        y = db.treatment(states, model, t, mode)
        gain = y - y[np.arange(len(y)), path[:, t], None]
        if gain.max() <= 0:
            continue
        x = db.X[states[t], :limit]
        # Rows with all effects tied contribute zero to every possible decision.
        z = np.any(gain != 0, axis=1)
        key, test = breaks(x[z], gain[z], db.dom[ids[z]], robust)
        if key > best:
            best = key
            candidate = dict(rule=[t] + test, amount=key[1], floor=key[0])
    return candidate


def impact(db, ids, model, alt, mode):
    def outcomes(rules):
        steps = db.path(ids, rules)[0]
        best = db.top[steps[1]]
        if mode == "reach":
            return (best > 0).astype(int)
        if mode == "ceiling":
            return best
        return db.top[steps[-1]]

    a = outcomes(model)
    b = outcomes(alt)
    d = b - a

    def example(sign):
        k = np.flatnonzero(sign * d > 0)
        if len(k) == 0:
            return None
        j = int(k[0])
        return [db.ids[ids[j]], int(a[j]), int(b[j])]

    return dict(
        net=int(d.sum()),
        better=int((d > 0).sum()),
        worse=int((d < 0).sum()),
        rescue=example(1),
        injury=example(-1),
    )


def challenge(db, ids, model, mode):
    # At most one deletion at a time. A rule that has no effect here is left undecided.
    active = deepcopy(model)
    log = []
    while active:
        trials = []
        for i, rule in enumerate(active):
            alt = active[:i] + active[i + 1 :]
            q = impact(db, ids, active, alt, mode)
            trials.append(dict(index=i, rule=rule, **q))
        choice = max(trials, key=lambda z: z["net"])
        log.append(trials)
        if choice["net"] <= 0:
            break
        del active[choice["index"]]
    return active, log


SPECS = {
    "full": ("pay", True, True),
    "coarse": ("pay", True, True),
    "plain": ("pay", False, False),
    "reach": ("reach", True, True),
    "ceiling": ("ceiling", True, True),
    "uncensored": ("pay", True, False),
}


def grow():
    db = Corpus()
    models = {k: [] for k in SPECS}
    history = []
    for t in range(10):
        new = np.flatnonzero(db.block == t)
        train = np.flatnonzero(db.block <= t)
        records = {}
        for key, (mode, robust, prune) in SPECS.items():
            model = models[key]
            before = db.measure(new, model)
            kept, tests = challenge(db, new, model, mode) if prune else (model, [])
            removed = len(model) - len(kept)
            limit = 27 if key == "coarse" else None
            edits = []
            # A refuted distinction cannot be immediately reintroduced unchanged.
            banned = [q for q in model if q not in kept]
            model = deepcopy(kept)
            for z in range(2):
                p = refine(db, train, model, mode, robust, limit)
                if not p or p["rule"] in banned:
                    break
                alt = model + [p["rule"]]
                q = impact(db, train, model, alt, mode)
                assert q["net"] == p["amount"] > 0
                edits.append(dict(**p, **q))
                model = alt
            models[key] = model
            records[key] = dict(
                before=before, attacks=tests, removed=removed, edits=edits, model=model
            )
        history.append(dict(t=t, n=len(train), cases=records))
        print(
            "ROUND46",
            t,
            len(train),
            records["full"]["before"]["result"],
            records["full"]["removed"],
            len(models["full"]),
            flush=True,
        )
    # Attribute final branch usage without another update.
    put(HERE / "rules.json", dict(width=db.width, history=history, models=models))


if __name__ == "__main__":
    grow()
