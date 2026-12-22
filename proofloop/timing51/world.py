"""Paid two-step forks. A route chooses a probe before it sees its outcome."""

from .council import HOME, c
from ..option50 import blind as prev
from .. import panels50, reserve50
import numpy as np
import json, gzip, sys
from pathlib import Path
from functools import lru_cache

f = prev.f
b, v = f.b, f.v
read, put, digest = f.read, f.put, f.digest
HISTORY = (panels50, reserve50)
N = 7
A = 3
ARMS = b.ARMS


@lru_cache(None)
def gene():
    return read(prev.HOME / "models.json")[-1]["gene"]


@lru_cache(None)
def signals():
    return [z["src"] for z in read(HOME / "programs.json") if "src" in z]


def sensors(pay, pts):
    y = np.asarray([a for a, x in pay])
    coord = np.asarray([x for a, x in pay])
    incumbent = coord[y.argmin()]

    def d(x):
        return int(np.sum(x != incumbent))

    ref = min(y[:-3])
    rank = lambda t: int((y < t - 1e-9).sum())
    r = [max(-12, min(12, rank(z) - rank(ref))) for z in y[-3:]]
    p = [
        int(y[-1] < min(y[:-1]) - 1e-9),
        int(len(set(pts)) > 1),
        int(d(coord[-1]) <= 1),
        int(y.argmin() >= len(y) - 3),
    ]
    extras = [c.execute(s, tuple(r), tuple(p)) for s in signals()]
    return (
        r
        + p
        + [
            rank(y[-1]),
            rank(y[-2]),
            rank(ref),
            len(set(pts)),
            d(coord[-1]),
            d(coord[-2]),
            int(len(y) - 1 - y.argmin()),
            len(set(y[-6:])),
            int(sum(z < -1e-9 for z in np.diff(y[-7:]))),
            *[d(np.asarray(t)) for t in pts[:3]],
            int(pts[0] == pts[1]),
            int(pts[0] == pts[2]),
        ]
        + extras
    )


def prefix(tape, route):
    state, pay, opts, x = b.init(tape, route)
    pay += (b.w.buy(tape, opts[0]),)
    mid = b.actions(tape, pay, state)[0]
    old = next((p for p in mid if p != mid[0]), None)
    mat = f.matrix(pay, old)
    step = f.propose(mat, gene(), {x for _, x in pay}, mid[0])
    probes = [mid[0], step, mid[3]]
    root = list(map(int, x[:18])) + sensors(pay, probes)
    return state, pay, mid, x, mat, probes, root


def branch(tape, context, probe):
    state, pay, mid, x, mat, probes, root = context
    path = pay + (probe,)
    pts = b.last(tape, path, state, mid)
    old = next((p for p in mid if p != probe[1]), None)
    sig, menu = f.alternatives(path, mid, pts, x, old, gene())
    # Continue from the probe even when it did not improve the best-so-far.
    # Use the old priorities and charge for both points.
    walk = f.propose((list(probe[1]), mat[1]), gene(), {z for _, z in path}, pts[0])
    choices = [menu[k] for k in (0, 5, 3, 2, 6)] + [walk, menu[4]]
    assert not {p for y, p in path}.intersection(choices)
    features = (
        sig[18:]
        + sensors(path, choices)
        + [int(menu[i] == menu[j]) for i, j in [(3, 5), (3, 6), (5, 0), (2, 0)]]
        + [int(walk == menu[3])]
    )
    return choices, features, pts


def execute(tape, context, early, late):
    *_, probes, root = context
    pay = context[1]
    i = early(root)
    q = b.w.buy(tape, probes[i])
    choices, features, _ = branch(tape, context, q)
    j = late(i, root, features)
    end = pay + (q, b.w.buy(tape, choices[j]))
    assert len(end) == len(set(z for _, z in end)) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return v.view(end), i * N + j, features


def expand(tape, context, refs=()):
    state, pay, mid, x, mat, probes, root = context
    tape.obj.reset()
    cache = {}

    def ask(z):
        if z not in cache:
            cache[z] = b.w.buy(tape, z)
        return cache[z]

    stages = []
    ends = []
    points = []
    features = []
    old = []
    for i, p in enumerate(probes):
        q = ask(p)
        floor = v.view(pay + (q,))
        choices, l, pts = branch(tape, context, q)
        if not i:
            old = [min(floor, ask(z)[0]) for z in pts]
        stages.append(floor)
        ends.extend(min(floor, ask(z)[0]) for z in choices)
        points.extend(choices)
        features.append(l)
    v.query_meter(tape.row, len(cache))
    assert len(set(probes + points)) <= len(cache)
    # Put all outcomes on one per-objective ordinal scale, preserving ties.
    vals = b.codes(ends + stages + old + [v.view(pay)] + list(refs))
    row = dict(
        root=root,
        late=features,
        y=vals[:21],
        stage=vals[21:24],
        old=vals[24:32],
        initial=vals[32],
        references=vals[33:],
        alias=f.alias(probes + points),
        calls=len(cache),
        start=len(tape.start),
    )
    return row, ends


def record(task, t, batch, phase, trial):
    table = {}
    for (tag, key, i, j, bare), tape in b.w.episodes(task, t, batch):
        if not bare:
            rec = {}
            scores = []
        for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
            context = prefix(tape, route)
            z, score = trial(tape, route, context)
            z["id"] = [phase, t, key, i, j, arm]
            rec[ARMS[arm]] = z
            scores.append(score)
        if bare:
            rec["front"] = [v.diff(a, u) for a, u in zip(scores, scores[1:])]
            table.setdefault(key, []).append(rec)
    return table


def dev(tape, route, context):
    v.query_meter(tape.row, 52 - len(tape.start))
    z, ends = expand(tape, context)
    return z, ends[0]


def replay(args):
    h, t, i, path = args
    tag = f"{h}_{t}{i}"
    table = record(HISTORY[h], t, i, 2 * h + i, dev)
    folder = (f.HERE, prev.HOME)[h]
    source = read(folder / f"{t}{i}.json")
    n = joint = calls = 0
    for key, group in table.items():
        for k, rec in enumerate(group):
            for arm in ARMS:
                z = rec[arm]
                prior = source[key][k][arm]
                w = prior["y"]
                assert z["root"][:18] == prior["x"][:18]
                assert b.codes(z["y"][:5] + [z["y"][6]] + z["old"]) == b.codes(
                    [w[q] for q in [0, 5, 3, 2, 6, 4]] + w[8:16]
                )
                if key[-1] == "0" and arm == "main":
                    joint += int(z["y"][2] < min(z["old"] + z["y"][1:2] + z["y"][3:5]))
                n += 1
                calls += z["calls"]
    with gzip.open(path / (tag + ".gz"), "wt") as fp:
        json.dump(table, fp, separators=(",", ":"))
    log = dict(name=tag, rows=n, calls=calls, digest=digest(table), joint=joint)
    print("REPLAY51", log, flush=True)
    return log


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.mkdir(parents=True, exist_ok=True)
    logs = b.w.parallel(
        replay,
        [
            (h, t, i, path)
            for h, task in enumerate(HISTORY)
            for i in (0, 1)
            for t in task.SIZES
        ],
    )
    assert sum(z["joint"] for z in logs) == 3
    put(HOME / "index.json", logs)
