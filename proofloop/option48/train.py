"""Induce commitments of length one or two. Never fit on the new confirmation set."""

from ..effect48 import blind as previous
from ..effect48.learn import *
from .. import review48

HOME = Path(__file__).parent
# A plan is (first branch, exercise other proposal on no immediate gain,
# exercise other proposal on an improvement). The choice of first branch
# only sees the common prefix. A plan can ignore either or both feedback states.
PLANS = [
    (0, 0, 0),
    (1, 0, 0),
    (0, 1, 1),
    (1, 1, 1),
    (0, 0, 1),
    (0, 1, 0),
    (1, 0, 1),
    (1, 1, 0),
]


def resolve(a, z):
    p = PLANS[a]
    return 2 if p[1 + z] else p[0]


def terminal(a, R):
    return resolve(a, R[1 + 2 * PLANS[a][0]][0])


def stream(folder):
    rows = history(folder)
    for r in rows:
        r["s"] = expand(r["s"])
    for (t, k), group in review48.unpack()[0].items():
        for z in group:
            for arm in review48.ARMS:
                r = z[arm]
                if r["reached"]:
                    rows.append(
                        dict(idx=[3, t, k, z["i"], z["j"], arm], s=r["s"], rel=r["rel"])
                    )
    return rows


def design(rows, tests):
    X = np.array([r["s"] for r in rows], dtype=int)
    M = np.stack([feature(f, X.T) > k for f, k, *_ in tests], axis=1)
    W = np.array(list(map(wave, rows)))
    Y = np.array(
        [[r["rel"][END[terminal(a, r["rel"])]][2] for a in range(8)] for r in rows]
    )
    return M, W, Y


def fit(M, W, Y, tests, arms):
    # For each possible program, delete a complete wave. Among all binary
    # gates and continuation pairs, maximize the worst remaining net wins.
    left = []
    right = []
    for w in sorted(set(W)):
        l = (~M[W == w]).T.astype(np.int64) @ Y[W == w]
        left.append(l)
        right.append(Y[W == w].sum(0) - l)
    left = np.array(left)
    right = np.array(right)
    best = -(10**14)
    for a, b in itertools.product(arms, repeat=2):
        v = left[:, :, a] + right[:, :, b]
        grade = score(v)
        i = int(np.argmax(grade))
        if grade[i] > best:
            best = int(grade[i])
            rule = [a] if a == b else [*tests[i][:2], a, b]
            margins = v[:, i].tolist()
    return dict(rule=rule, margin=margins)


def run(folder):
    rows = stream(folder)
    log = read(HERE / "weights.json")
    tests = []
    archive = set()
    past = []
    trace = []
    groups = dict(
        active=list(range(8)),
        blind=list(range(4)),
        single=[0, 1],
        forceF=[0, 2, 4, 5],
        forceL=[1, 3, 6, 7],
    )
    policy = {"active": dict(rule=[0])}
    for w in range(8):
        units = [r for r in rows if wave(r) == w]
        pre = {}
        examples = []
        for k, p in policy.items():
            out = []
            for r in units:
                a = choose(p["rule"], r["s"])
                R = r["rel"]
                v = R[END[terminal(a, R)]][2]
                out.append(v)
                if k == "active" and v < max(R[j][2] for j in END):
                    examples.append([r["idx"], a, v])
            pre[k] = sum(out)
        past += units
        # Reuse exactly the split proposals available up through this wave.
        if w < len(log):
            for name, p in sorted(log[w]["models"].items()):
                split = p.get("split", p["rule"])
                if len(split) < 2:
                    continue
                sig = tuple(split[0]) + (split[1],)
                if sig not in archive:
                    tests.append(split)
                    archive.add(sig)
        M, W, Y = design(past, tests)
        policy = {k: fit(M, W, Y, tests, arms) for k, arms in groups.items()}
        # A feature can shift purchases without changing action capacity.
        obj = dict(
            n=len(units),
            tests=len(tests),
            pre=pre,
            models=policy,
            miss=len(examples),
            examples=examples[:4],
        )
        trace.append(obj)
        print("OPTIONS48", w, pre, policy["active"], flush=True)
    put(HOME / "cycles.json", trace)
    return trace


if __name__ == "__main__":
    run(Path(sys.argv[1]))
