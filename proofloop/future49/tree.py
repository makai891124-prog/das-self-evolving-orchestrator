"""Physical purchase trees. No domain identifiers or unpaid labels in decisions."""

from ..effect48 import world as w
from .. import panels48, reserve48, panels47, reserve47
from .council import HERE
from pathlib import Path
import gzip, json, sys, itertools
from functools import lru_cache
import numpy as np

v = w.v
read, put, digest = w.read, w.put, w.digest
PANELS = (panels47, reserve47, panels48, reserve48)
ARMS = ("main", "cut", "bare")


def actions(tape, pay, state):
    _, n, law, f, r, _, _ = state
    pts, miss = w.read_modes(tape, pay, n, law, f, r)
    used = {x for _, x in pay}
    opts = [x for x in tape.menu(pay, len(pay) - len(tape.start)) if x not in used]

    def distance(x):
        return round(sum((a - b) ** 2 for a, b in zip(x, pts[0])), 8)

    far = max(opts, key=distance) if opts else pts[0]
    return (pts[0], pts[1], pts[3], far), pts, miss


def init(tape, route):
    state = w.base.start(tape, route)
    pay = state[0]
    for _ in range(2):
        pay += (w.buy(tape, w.base.move(tape, pay, state, 0)),)
    opts, allpts, miss = actions(tape, pay, state)
    sig = w.old.fields(state[4], state[2], w.old.sense(pay, allpts, miss))
    return state, pay, opts, sig + [len(set(opts))]


def last(tape, pay, state, mid):
    opts = actions(tape, pay, state)[0]
    # Reserved points remain available, except the one physically purchased.
    return opts + tuple(z if z != pay[-1][1] else opts[0] for z in mid)


def observe(pay, mid):
    # All ranks on one common ledger. No candidate score at step 54.
    values = np.array([y for y, x in pay])
    ranks = (values[:, None] > values + 1e-9).sum(1).tolist()

    def close(z):
        x = np.asarray([p for _, p in pay[:-1]], float)
        i = int(np.argmin(np.round(((x - z) ** 2).sum(1), 8)))
        return ranks[i]

    return ranks[-3:] + [
        min(ranks[:-1]),
        close(pay[-1][1]),
        close(mid[0]),
        len(set(mid)),
    ]


def codes(values):
    unique = sorted(set(values))
    rank = {unique[0]: 0}
    for a, b in zip(unique, unique[1:]):
        rank[b] = rank[a] + v.diff(a, b)
    for i, x in enumerate(unique):
        for y in unique[i + 1 :]:
            assert int(rank[y] > rank[x]) == v.diff(x, y)
    return [rank[y] for y in values]


def explore(tape, route):
    state, pay, opts, x = init(tape, route)
    v.query_meter(tape.row, 51 - len(tape.start))
    tape.obj.reset()
    bank = {}
    ids = {}

    def get(z):
        if z not in bank:
            ids[z] = len(bank)
            bank[z] = w.buy(tape, z)
        return bank[z]

    paths = {}
    obs = []
    end = []
    actions54 = []
    order = []
    for u in opts:
        if u not in paths:
            first = pay + (get(u),)
            mid = actions(tape, first, state)[0]
            table = {}
            for z in mid:
                if z not in table:
                    prefix = first + (get(z),)
                    signal = observe(prefix, mid)
                    nextpts = last(tape, prefix, state, mid)
                    assert not set(nextpts).intersection(t for _, t in prefix)
                    scores = [min(v.view(prefix), get(p)[0]) for p in nextpts]
                    table[z] = (
                        signal,
                        scores,
                        [ids[p] for p in nextpts],
                        [ids[u], ids[z]],
                    )
            paths[u] = [table[z] for z in mid]
        for sig, score, a, o in paths[u]:
            obs.append(sig)
            end.extend(score)
            actions54.extend(a)
            order.append(o)
    v.query_meter(tape.row, len(bank))
    assert len(end) == 128
    return dict(
        x=x,
        obs=obs,
        scores=codes(end),
        moves=actions54,
        order=order,
        calls=len(bank),
        prefix=len(tape.start),
    ), end


def gather(job):
    st, t, b, folder = job
    panel = PANELS[st]
    rows = []
    for (tag, key, i, j, bare), tape in w.episodes(panel, t, b):
        for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
            row, _ = explore(tape, route)
            rows.append(dict(id=[2 * st + b, t, key, i, j, arm], **row))
    name = f"{st}_{t}{b}"
    with gzip.open(
        folder / (name + ".gz"), "wt", encoding="utf8", compresslevel=1
    ) as f:
        json.dump(rows, f, separators=(",", ":"))
    print("BRANCH49", name, len(rows), sum(r["calls"] for r in rows), flush=True)
    return dict(name=name, n=len(rows), sha=digest(rows))


def history(folder):
    for item in read(HERE / "index.json"):
        with gzip.open(folder / (item["name"] + ".gz"), "rt", encoding="utf8") as f:
            rows = json.load(f)
        assert digest(rows) == item["sha"]
        yield from rows


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    folder.mkdir(parents=True, exist_ok=True)
    jobs = [
        (i, t, b, folder)
        for i, p in enumerate(PANELS)
        for t in p.SIZES
        for b in range(2)
    ]
    put(HERE / "index.json", w.parallel(gather, jobs))
