"""Finite observation language. Branch and acquisition programs consume different inputs."""

from .world import *


@lru_cache(None)
def generators():
    return [d["src"] for d in read(HERE / "proposals.json")["programs"]]


def measurements(r, obs):
    return list(obs) + [execute(s, tuple(r), tuple(obs[:4])) for s in generators()]


def language(width):
    yield from (["id", i, i] for i in range(width))
    for i, j in itertools.combinations(range(width), 2):
        for op in ("minus", "times", "plus"):
            yield [op, i, j]


def feature(rule, p):
    op, i, j = rule
    a, b = p[i], p[j]
    if op == "id":
        return a
    if op == "minus":
        return a - b
    if op == "times":
        return a * b
    if op == "plus":
        return a + b
    raise ValueError(op)


def choose(rule, p, reverse=False):
    if len(rule) == 1:
        return rule[0]
    f, k, a, b = rule
    return b if bool(feature(f, p) > k) != reverse else a


def query(model, x):
    if not x:
        return 0
    return choose(model["gate"], x)


def action(model, x, r, obs, control="real"):
    if not x:
        return 0
    q = query(model, x)
    if not q or control == "withdraw":
        return choose(model["free"], x)
    if control == "blind":
        return model["constant"]
    if control == "prior":
        return 1 if x[39] > 16 else 2
    return choose(model["route"], measurements(r, obs), control == "opposite")


def assignment(model, row, control="real", substitute=None):
    x = row["x"]
    q = query(model, x)
    if control == "withdraw":
        q = 0
    return 3 * q + action(
        model, x, row["r"], row["obs"][q] if substitute is None else substitute, control
    )


def deploy(tape, route, model):
    state = start(tape, route)
    pay, n, law, f, r, pts, x = state
    q = query(model, x)
    physical = list(pay)
    cached = {}
    obs = []
    if q:
        z = candidates(tape, pay, pts)[q]
        pref = buy(tape, z)
        physical.append(pref)
        cached[z] = pref
        obs = response(pay, n, pref)
    a = action(model, x, r, obs)
    path = pay
    while len(physical) < 54:
        z = move(tape, path, state, a)
        if z not in cached:
            cached[z] = buy(tape, z)
            physical.append(cached[z])
        path += (cached[z],)
    assert len({z for _, z in physical}) == len(physical) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return state, physical, 3 * q + a, obs
