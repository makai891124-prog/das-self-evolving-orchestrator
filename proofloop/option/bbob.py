"""Independent IOH BBOB function calls, not a trace cache. No policy fitting."""

from .blind import *
from math import log1p


def choices(d, seed, off):
    rng = Random(seed)

    def random_point():
        return [rng.uniform(-5.0, 5.0) for _ in range(d)]

    prefix = [random_point() for _ in range(12)]
    offsets = [[rng.gauss(0, 1) for _ in range(d)] for i in range(6)]
    if off:
        far = [random_point() for _ in range(6)]
    else:
        from scipy.stats import qmc

        far = (10 * qmc.Halton(d, scramble=True, seed=seed).random(6) - 5).tolist()
    return prefix, offsets, far


def live(problem, design, p, reverse, trace=False):
    problem.reset()
    prefix, offsets, far = design
    initial = [problem(x) for x in prefix]
    prior = min(initial)
    width = max(1e-12, max(initial) - prior)
    center = prefix[initial.index(prior)]
    near = [
        [min(5.0, max(-5.0, z + u)) for z, u in zip(center, delta)] for delta in offsets
    ]
    arms = [near, far][:: (-1 if reverse else 1)]
    s = [[0], [0]]
    # Anonymous identities. Each inner curve only sees its own purchases.
    state = Task("field0", "field4", 1, 1, 6, s[0], s[1], [], [])
    best = [prior, prior]
    calls = [0, 0]
    actions = []

    def buy(h):
        z = problem(arms[h][calls[h]])
        best[h] = min(best[h], z)
        s[h].append(min(1000000, round(1000 * (prior - best[h]) / width)))
        calls[h] += 1

    while sum(calls) < 6:
        n = sum(calls)
        if type(p) == int:
            h = 0 if n < p else 1
            act = h if h or p == 6 else 2
        else:
            i, j = calls
            l, m = at(state, i, j)
            f = signal(state, i, j, l, m)
            if type(p) == tuple:
                f = (*f[:2], 0, 0, 1, 0, 0, *f[7:11], 0, 0)
                act = lookup(p[0], n, f, l, m)
            else:
                act = lookup(p, n, f, l, m)
        actions.append(act)
        for _ in range(1 if act >= 2 else 6 - n):
            buy(act % 2)
    if problem.state.evaluations != 18:
        raise ValueError("unpaid")
    # Only the scorer can access the target.
    target = problem.optimum.y
    final = min(best)
    if abs(problem.state.current_best.y - final) > 1e-7:
        raise ValueError("IOH mismatch")
    if trace:
        return calls, actions
    return (
        log1p(max(0.0, final - target)),
        calls[0],
        len(actions),
        sum(a % 2 != b % 2 for a, b in zip(actions, actions[1:])),
    )


def report(rows):
    base = [v["left"][0] for v in rows]
    return {
        k: dict(
            n=len(rows),
            log_error=round(sum(u[k][0] for u in rows) / len(rows), 7),
            win=sum(v[k][0] < b for v, b in zip(rows, base)),
            harm=sum(v[k][0] > b for v, b in zip(rows, base)),
            switches=sum(v[k][3] for v in rows),
            bought_left=sum(v[k][1] for v in rows),
            split=sum(0 < v[k][1] < 6 for v in rows),
        )
        for k in rows[0]
    }


def test(save):
    import ioh

    if seal() != read(HOME / "lock.json"):
        raise ValueError("unfrozen")
    out = {}
    for off in (False, True):
        ps = policies(off)
        if any(set(p[0]["axes"]) & {7, 8} for p in ps.values()):
            raise ValueError("non-anonymous")
        ps.update(
            left=6,
            right=0,
            split=3,
            greedy="greedy",
            silent=(ps["2"],),
            blind_balanced=(ps["balanced"],),
        )
        sub = {False: [], True: []}
        for fid in range(1, 25):
            for dim in (2, 5, 10):
                for inst in range(1, 6):
                    f = ioh.get_problem(
                        fid,
                        instance=inst,
                        dimension=dim,
                        problem_class=ioh.ProblemClass.BBOB,
                    )
                    sample = choices(dim, 2600000 + 10000 * fid + 100 * dim + inst, off)
                    for reverse in (False, True):
                        row = {k: live(f, sample, p, reverse) for k, p in ps.items()}
                        sub[reverse].append(row)
        for rev, rows in sub.items():
            r = report(rows)
            out[str((off, rev))] = dict(
                overall=r,
                by_function=[report(rows[i : i + 15]) for i in range(0, len(rows), 15)],
            )
            print(off, rev, {k: v["log_error"] for k, v in r.items()}, flush=True)
    put(save, out)


if __name__ == "__main__":
    test(Path(sys.argv[1]) if len(sys.argv) > 1 else HOME / "bbob.json")
