"""Generate a conditional rule and known refutations over a shared 53-purchase history."""

from .. import retest49 as r
from pathlib import Path
import numpy as np
from functools import lru_cache
from itertools import combinations

b = r.b
ROOT = Path(__file__).parent


def signature(opts):
    ids = {}
    return [ids.setdefault(x, len(ids)) for x in opts]


def observations(x, obs, m):
    # No losses for offered points. Equality at arbitrary positions is observable.
    alias = [int(m[i] == m[j]) for i, j in combinations(range(8), 2)]
    return (
        list(x)
        + list(obs)
        + list(b.bits(tuple(obs)))
        + alias
        + [len(set(m)), len(set(m[:4])), len(set(m[4:])), len(set(m[:4]) & set(m[4:]))]
    )


def features(row):
    return observations(row["x"], row["obs"][0], row["moves"][:8])


def act(rule, row):
    k, t, l, h = rule
    return h if row[k] > t else l


def generate(path):
    for tag in r.f.TAGS:
        for batch in range(2):
            for _, rows in b.read(path / f"{tag}{batch}.json").items():
                for rec in rows:
                    for arm in b.ARMS:
                        yield rec[arm]


def train(rows):
    X = np.asarray([features(z) for z in rows])
    Y = np.asarray([z["scores"][:8] for z in rows])
    M = np.asarray([z["moves"][:8] for z in rows])
    A = b.groups(rows)
    tests = []
    for i, col in enumerate(X.T):
        cuts = np.unique(col)
        if len(cuts) > 12:
            cuts = np.unique(np.quantile(col, np.arange(0.1, 1, 0.1), method="lower"))
        tests.extend((i, int(t)) for t in cuts if t < col.max())
    # Learning uses the old outcome matrix. Both directions are generated.
    L = np.column_stack([X[:, k] <= t for k, t in tests])
    values = np.zeros((3 * b.D, len(tests), 8, 2), np.int32)
    for g in np.unique(A):
        a = A == g
        margin = np.sign(Y[a, :1] - Y[a])
        lo = L[a].T.astype(float) @ margin.astype(float)
        values[g, :, :, :] = np.stack([lo, margin.sum(0) - lo], axis=2)
    # If an intervention cannot alter paid points, it carries no information.
    placed = values[:, :, :, 0, None] + values[:, :, None, :, 1]
    split = placed.reshape(3, b.D, -1)
    earned = split.sum((0, 1))
    by_domain = split.sum(0)
    trimmed = earned - np.maximum(np.sort(by_domain, axis=0)[-2:], 0).sum(0)
    by_arm = split.sum(1).min(0)
    context, l, h = np.indices(placed.shape[1:]).reshape(3, -1)
    col = np.array([k for k, _ in tests])[context]
    nontrivial = (l != h) & (l != 4) & (h != 4)

    def best(mask, *args):
        ids = np.flatnonzero(mask & nontrivial)
        for v in args:
            ids = ids[v[ids] == v[ids].max()]
        i = ids[0]
        return [*tests[context[i]], int(l[i]), int(h[i])]

    def fit(mask):
        return best(mask, np.minimum(trimmed, by_arm), trimmed, earned)

    guards = dict(
        combined=fit(col >= 0),
        prior=fit(col < len(rows[0]["x"])),
        fresh=fit((l < 4) & (h < 4)),
        reserve=fit(((l >= 5) | (l == 0)) & ((h >= 5) | (h == 0))),
        rank=fit((col >= 94) & (col < 118)),
        pooled=best(col >= 0, earned),
        model=fit((col == 116) | (col == 117)),
        forced=fit((l >= 5) & (h < 4) | (h >= 5) & (l < 4)),
    )
    k, t, left, right = guards["combined"]
    j = np.where(X[:, k] <= t, left, right)
    chosen = Y[np.arange(len(rows)), j]
    duel = np.sign(Y - chosen[:, None])
    # Automated decisions about which intervention or two-family removal is most dangerous.
    adversary = int(duel.sum(0).argmin())
    domain = np.zeros((b.D, 8), int)
    np.add.at(domain, A % b.D, duel)
    drop = sorted(range(b.D), key=lambda i: (-domain[i, 0], i))[:2]
    votes = duel[:, 0]
    facts = dict(
        adversary=adversary,
        versus=duel.sum(0).tolist(),
        families=[b.DOMAINS[i] for i in drop],
        rest=int(votes[~np.isin(A % b.D, drop)].sum()),
        points=int((M[np.arange(len(rows)), j] != M[:, 0]).sum()),
        effective=int((votes != 0).sum()),
    )
    return dict(models=guards, attack=facts)


def stream():
    old = list(generate(b.HERE)) + list(generate(r.h.HOME))
    history = []
    log = []
    for i in range(8, 12):
        rows = [z for z in old if z["id"][0] == i]
        history.extend(rows)
        pre = {}
        if log:
            for name, rule in log[-1]["models"].items():
                pre[name] = r.f.count(
                    r.f.diff(z["scores"][act(rule, features(z))], z["scores"][0])
                    for z in rows
                )
        item = train(history)
        item.update(phase=i, n=len(rows), pre=pre)
        print(
            "UPDATE49",
            i,
            item["models"]["combined"],
            item["attack"],
            pre.get("combined"),
            flush=True,
        )
        log.append(item)
    return log


if __name__ == "__main__":
    b.put(ROOT / "models.json", stream())
