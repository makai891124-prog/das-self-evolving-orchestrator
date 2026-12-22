"""Use an automatically chosen fixed rival plus separate first/last swap challenges."""

from .. import review51 as r
from collections import defaultdict, Counter
from pathlib import Path
import numpy as np
import sys

t = r.t
HOME = Path(__file__).parent


def stream(path):
    yield from t.archive(path)
    for i in (0, 1):
        data = []
        for tag in r.TAGS:
            data += t.flatten(t.read(t.HOME / f"{tag}{i}.json"))
        yield data


def outcomes(Y, X):
    g = t.gain(Y)

    def against(z):
        return np.sign(z[:, None] - Y)

    v50 = against(Y[np.arange(len(Y)), (X[:, 4] <= 0).astype(int)])
    # The hardest common path is rediscovered in each training prefix.
    ref = int((g + v50).sum(0).argmax())
    return g, v50, against(Y[:, ref]), ref


def build(data, rows):
    X, L, Y, D = data
    g, v50, fixed, ref = outcomes(Y, X)
    payoff = g + v50 + fixed
    stage = np.array([q["stage"] for q in rows])
    debt = np.sign(stage - stage[:, :1]).repeat(7, axis=1)
    # Count rescue after a strict deficit, including both successful and harmful attempts.
    recovery = np.maximum(debt, 0) * payoff
    names = {}
    for family, reward in [
        ("duel", payoff),
        ("repay", payoff + recovery),
        ("future", v50 + fixed),
    ]:
        for w in (0, 2):
            active = 4 * reward + w * t.centered(reward)
            endings = []
            net = []
            for i in range(t.A):
                tree = t.tree(
                    L[:, i], active[:, 7 * i : 7 * i + 7], 1, range(L.shape[-1])
                )
                j = [7 * i + t.decision(tree, x) for x in L[:, i]]
                endings.append(tree)
                net.append(reward[np.arange(len(Y)), j])
            branches = np.array(net).T
            for d in (0, 1, 2):
                prefix = t.tree(
                    X, 4 * branches + w * t.centered(branches), d, range(X.shape[-1])
                )
                names[f"{family}{w}_{d}"] = dict(early=prefix, late=endings)
            if family == "duel":
                names[f"stay{w}"] = dict(early=0, late=endings)
                names[f"plain{w}"] = dict(early=1, late=endings)
    return names, ref


def evaluate(model, rows, target):
    # Counter-tests on a later wave, before any update. Swapping the first
    # purchase means the recipient still chooses its own continuation.
    X, L, Y, D = t.arrays(rows)
    g, v50, _, _ = outcomes(Y, X)
    V = g + v50
    idx = np.arange(len(Y))
    j = np.array(
        [
            [7 * i + t.decision(rule, x) for x in L[:, i]]
            for i, rule in enumerate(model["late"])
        ]
    ).T
    i = np.array([t.decision(model["early"], x) for x in X])
    chosen = j[idx, i]
    late = V[idx[:, None], j]
    swap = t.centered(late)[idx, i]
    gain = t.centered(V)[idx, chosen]
    fixed = np.sign(Y[:, target] - Y[idx, chosen])
    net = g[idx, chosen]
    prior = v50[idx, chosen]
    # Find empirical action swaps that refute the proposal.
    test = late[idx, i]
    changed = late.max(1) - test
    miss = int(np.sum(changed > 0))
    groups = [np.array([z["id"][5] == a for z in rows]) for a in range(3)]
    return dict(
        n=len(rows),
        v49=int(net.sum()),
        v50=int(prior.sum()),
        fixed=int(fixed.sum()),
        early4=int(swap.sum()),
        all4=int(gain.sum()),
        fail=miss,
        arm=[int((net[a] + prior[a]).sum()) for a in groups],
        witness=rows[int(changed.argmax())]["id"] if miss else None,
    )


def challenge(past):
    ans = {}
    for name in past[0]:
        series = [g[name] for g in past]
        v49, v50, fixed, early, both = [
            sum(z[k] for z in series) for k in ("v49", "v50", "fixed", "early4", "all4")
        ]
        arm = min(sum(z["arm"][i] for z in series) for i in range(3))
        # A static first purchase gets zero, not a fictitious timing win.
        ans[name] = [
            min(4 * v49, 4 * v50, 4 * fixed, 4 * arm, both),
            min(v49, v50, fixed),
            arm,
            early,
            both,
        ]
    return max(ans, key=ans.get), ans


def train(path):
    old = t.read(t.HOME / "models.json")[-1]
    history = []
    grades = []
    log = []
    for j, rows in enumerate(stream(path)):
        if j:
            grades.append({k: evaluate(u, rows, ref) for k, u in active.items()})
        history += rows
        active, ref = build(t.arrays(history), history)
        key, table = challenge(grades) if grades else ("duel0_0", {})
        stage = dict(
            selected=key,
            n=len(history),
            rival=ref,
            challenge=table,
            models=dict(active),
            checks=grades[-1] if grades else {},
        )
        stage["models"]["fixed"] = old["models"]["fixed"]
        stage["models"]["wave4"] = old["models"][old["selected"]]
        stage["models"]["current_fixed"] = dict(early=ref // 7, late=[ref % 7] * 3)
        stage["models"]["no_update"] = dict(early=0, late=[0] * 3)
        log.append(stage)
        print(
            "RENEW51",
            j,
            len(history),
            key,
            ref,
            table.get(key),
            active[key],
            flush=True,
        )
    t.put(HOME / "models.json", log)


if __name__ == "__main__":
    train(Path(sys.argv[1]))
