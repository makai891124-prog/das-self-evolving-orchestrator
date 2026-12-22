"""The deployed router has no access to scores for unbought actions or to task IDs."""

from .trees import *


@lru_cache(None)
def programs():
    return [x["src"] for x in read(HERE / "proposals.json")["programs"]]


def fields(r, law, obs):
    p, pts, miss, geo = obs
    p = tuple(p)
    base = prior.static(r, law) + observations(r, p, pts, miss)
    # Observed summaries, geometry, then compiler-checked local proposals.
    diffs = [v - w for a in (1, 2, 3) for v, w in zip(geo[9 * a : 9 * a + 9], geo[:9])]
    return (
        base
        + list(geo)
        + diffs
        + [execute(code, tuple(r), tuple(pts)) for code in programs()]
    )


def act(t, x, rules):
    a = 0
    for h, j, threshold, side, target in rules:
        if h == t and int(x[j] > threshold) == side:
            a = target
    return a


def live(tape, route, rules):
    path, n, law, f = early(tape, route)
    r = signs(path, n)
    seq = []
    for t in range(5):
        points, miss = read_modes(tape, path, n, law, f, r)
        a = (
            act(t, fields(r, law, sense(path, points, miss)), rules)
            if min(r) < 0
            else 0
        )
        path += (buy(tape, points[a]),)
        seq.append(a)
    assert len(set(x for y, x in path)) == len(path) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return path, seq


def replay(row, rules, cut=None):
    i = 0
    seq = []
    for t in range(5):
        obs, e = row["nodes"][i]
        a = act(t, fields(row["r"], row["law"], obs), rules)
        if cut and t == cut[0]:
            a = cut[1]
        seq.append(a)
        i = e[a]
    assert i < 0
    return seq, -1 - i
