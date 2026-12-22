"""Counterfactual split induction with whole-wave deletion and online weight updates."""

from .policy import *


def wave(r):
    stage, t, key, *_ = r["idx"]
    return stage * 2 + int(key[0])


class Language:
    def __init__(self, inputs, forms):
        self.forms = forms
        self.vals = []
        self.ends = []
        self.ids = []
        off = 0
        for form in forms:
            vals, idx = np.unique(feature(form, inputs.T), return_inverse=True)
            self.vals.append(vals)
            self.ids.append(idx + off)
            off += len(vals)
            self.ends.append(off - 1)
        self.ids = np.asarray(self.ids, np.int32)
        self.ends = np.asarray(self.ends)
        self.n = off

    def cuts(self, M, W):
        # Every observed integer threshold. Bin labels are recomputed in each wave.
        count = self.n
        blocks = []
        for w in sorted(set(W)):
            ids = self.ids[:, W == w].ravel()
            Z = M[W == w]
            acc = np.array(
                [
                    np.bincount(
                        ids, weights=np.tile(x, len(self.forms)), minlength=count
                    )
                    for x in Z.T
                ],
                dtype=np.int64,
            ).cumsum(axis=1)
            left = acc.copy()
            for i in range(1, len(self.ends)):
                first = self.ends[i - 1] + 1
                left[:, first : self.ends[i] + 1] -= acc[:, first - 1, None]
            assert (left[:, self.ends] == Z.sum(0)[:, None]).all()
            blocks.append(left)
        return np.stack(blocks, axis=0)

    def rule(self, z, a, b):
        if a == b:
            return [a]
        i = int(np.searchsorted(self.ends, z))
        j = z - (int(self.ends[i - 1]) + 1 if i else 0)
        return [self.forms[i], int(self.vals[i][j]), a, b]


def floor(M):
    if len(M) == 1:
        return M[0]
    return M.sum(0) - M.max(0)


def score(M):
    return floor(M) * 100000 + M.sum(0)


def search(lang, mat, W):
    sums = lang.cuts(mat, W)
    totals = sums[:, :, lang.ends[0]]
    base = int(np.argmax(score(totals)))
    top = int(score(totals)[base])
    best = [base]
    for a, b in itertools.permutations(range(mat.shape[1]), 2):
        net = sums[:, a, :] + totals[:, b, None] - sums[:, b, :]
        v = score(net)
        v[lang.ends] = -(10**14)
        z = int(np.argmax(v))
        if v[z] > top:
            top = int(v[z])
            best = lang.rule(z, a, b)
    return best, base


def gate(lang, delta, W, q):
    # Delta has two columns, improvement vs walking away and vs the
    # identical physical purchase with the decision channel disconnected.
    sums = lang.cuts(delta, W)
    totals = sums[:, :, lang.ends[0]]
    best = 0
    rule = [0]
    margins = []
    for a, b, v in [(0, q, totals[:, :, None] - sums), (q, 0, sums)]:
        # Force incremental evidence to survive the same challenge as the action.
        grades = np.minimum(score(v)[0], score(v)[1])
        z = int(np.argmax(grades))
        if int(grades[z]) > best:
            best = int(grades[z])
            rule = [q] if z in lang.ends else lang.rule(z, a, b)
            margins = v[:, :, z].tolist()
    return best, rule, margins


def propose(rows, no_model=False):
    X = np.array([r["x"] for r in rows])
    W = np.array(list(map(wave, rows)))
    Y = np.array([r["y"] for r in rows])
    I = np.arange(len(rows))
    G = Language(X, [["id", i, i] for i in range(X.shape[1])])
    free, static = search(G, Y[:, :3], W)
    el = np.array([r["el"] for r in rows])
    timing, _ = search(G, np.stack([el, -el], 1), W)
    walk = Y[I, [choose(free, x) for x in X]]
    baseline = dict(gate=[0], free=free, constant=static, route=[static])
    log = []
    for q in range(1, NQ):
        V = np.array([measurements(r["r"], r["obs"][q]) for r in rows])
        if no_model:
            V = V[:, :12]
        F = Language(V, list(language(V.shape[1])))
        B = Y[:, 3 * q : 3 * q + 3]
        dec, constant = search(F, B, W)
        act = np.array([choose(dec, p) for p in V])
        obs = B[I, act]
        no = B[:, constant]
        d = np.stack([obs - walk, obs - no], axis=1)
        score_, g, m = gate(G, d, W, q)
        mask = np.array([choose(g, x) != 0 for x in X])
        model = dict(gate=g, free=free, constant=constant, route=dec)
        log.append(
            dict(
                q=q,
                views=F.n - len(F.ends),
                model=model,
                margin=m,
                rank=score_,
                purchases=int(mask.sum()),
                benefit=d[mask].sum(0).tolist(),
                ceiling=int(B.max(1).sum()),
                fixed=B.sum(0).tolist(),
                always=int(obs.sum()),
            )
        )
    winner = max(log, key=lambda z: z["rank"])
    model = winner["model"] if winner["rank"] > 0 else baseline
    return dict(
        model=model, timing=timing, log=log, free_net=int(walk.sum()), rows=len(rows)
    )


def judge(model, rows):
    keys = ("real", "withdraw", "blind", "opposite")
    scores = {k: [] for k in keys}
    calls = 0
    mistakes = []
    helpful = []
    for r in rows:
        ids = {k: assignment(model, r, k) for k in keys}
        for k, i in ids.items():
            scores[k].append(r["y"][i])
        j = ids["real"]
        if j < 3:
            continue
        calls += 1
        p = [r["idx"], j, ids["withdraw"], ids["blind"], [scores[k][-1] for k in keys]]
        if scores["real"][-1] < max(scores[k][-1] for k in ("withdraw", "blind")):
            mistakes.append(p)
        if scores["real"][-1] > max(scores[k][-1] for k in ("withdraw", "blind")):
            helpful.append(p)
    return dict(
        n=len(rows),
        calls=calls,
        net={k: sum(v) for k, v in scores.items()},
        losses=len(mistakes),
        wins=len(helpful),
        falsifiers=mistakes[:4],
        success=helpful[:4],
    )


def learn(folder):
    rows = history(folder)
    train = []
    old = dict(gate=[0], free=[0], constant=0, route=[0])
    log = []
    for k in range(4):
        new = [r for r in rows if wave(r) == k]
        pre = judge(old, new)
        train.extend(new)
        obj = propose(train)
        old = obj["model"]
        post = judge(old, train)
        print("STEP47", k, pre["net"], old, post["net"], flush=True)
        log.append(dict(pre=pre, post=post, **obj))
    put(HERE / "updates.json", log)
    return log


if __name__ == "__main__":
    learn(Path(sys.argv[1]))
