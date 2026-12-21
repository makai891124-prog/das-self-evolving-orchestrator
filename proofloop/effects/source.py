"""Delayed paid decisions. Infer the coordinates of the existing black box at run time."""

from ..relations.blind import *
from dataclasses import fields, is_dataclass
from ..relations import blind as old
import json

HOME = Path(__file__).resolve().parent
OLD = read(ROOT / "order.json")


def restore(tag, cache):
    doc = read(ROOT / (tag + ".json"))
    groups = [{}, {}]
    for key, meta in doc["sources"].items():
        rows = read(cache / (key + ".json"))["rows"]
        local = [[a, b, {j: w[j] for j in e.LOCAL}] for a, b, w in rows]
        for group, part, z in zip(groups, (rows, local), ("trace", "isolated")):
            if e.hash_of(part) != meta[z]:
                raise ValueError("unverified trace")
            group[key] = dict(rows=part, telemetry=doc["telemetry"][key])
    return groups


def key(v):
    return (SOURCES[v[8]],) * 2 + (v[9],)


def flatten(obj, prefix=()):
    if is_dataclass(obj):
        for f in fields(obj):
            yield from flatten(getattr(obj, f.name), prefix + (f.name,))
    elif isinstance(obj, (tuple, list)):
        for i, z in enumerate(obj):
            yield from flatten(z, prefix + (i,))
    elif type(obj) in (bool, int):
        yield prefix, int(obj)
    else:
        raise ValueError("nonscalar")


def run_one(v, seq):
    p = v[:8] + (0,)
    k = key(v)
    for event in seq:
        p, d, actions = step(k, p, event)
        z = event[1][actions[0]]
        yield (p, d, actions, z)


def replay41(banks):
    groups = Counter()
    cases = set()
    streams = Counter()
    order = read(ROOT.parent / "observation_credit.json")
    if (
        order["new"],
        order["moved"],
        order["unmodified"]["risk_changed"],
        order["learned"]["risk_changed"],
    ) != (15, 6, 0, 0):
        raise ValueError("attribution changed")
    errors = []
    for tag, bank in banks.items():
        for v in map(tuple, OLD["withheld"][0]):
            if risk(OLD["trees"]["learned"], v):
                continue
            routes_ = bank[False, (14, 23)[v[10]], bool(v[11])]
            traces = [list(run_one(v, r)) for r in routes_]
            changes = [
                [n for n, (_, d, _, _) in enumerate(t, 1) if any(d)] for t in traces
            ]
            issued = [z[2][0] for t in traces for z in t]
            for t, r in zip(traces, routes_):
                if any(z[3] != ev[1][0] for z, ev in zip(t, r)):
                    raise ValueError("live differs")
            if any(changes):
                groups[tag] += 1
                cases.add(v)
                errors.append([tag, v, changes])
                for t, m in zip(traces, changes):
                    if m:
                        streams[
                            str(
                                (
                                    m[0],
                                    *(int(any(col)) for col in zip(*(z[1] for z in t))),
                                    int(any(issued)),
                                )
                            )
                        ] += 1
        if (
            groups[tag]
            != read(ROOT / (tag + ".json"))["ordering"]["calls_all"]["learned"][
                "overturned"
            ]
        ):
            raise ValueError("count drift")
    return dict(groups=groups, states=len(cases), streams=streams, errors=errors)


def sample_pairs(seed, n, exclude):
    # All challenge pairs agree on the first allocation. The old mask,
    # routing, block sequence and prices will be fixed by the independent judge.
    rng = Random(seed)
    cases = []
    for _ in range(300000):
        a = tuple(rng.choice(tuple(sorted({0, *vs}))) for vs in LEVELS[:10])
        alt = list(a)
        same = len(cases) % 2 == 0
        ids = rng.sample(range(8), rng.randint(1, 5))
        if not same:
            ids.append(8)
        for j in ids:
            alt[j] = rng.choice(sorted({0, *LEVELS[j]} - {a[j]}))
        b = tuple(alt)
        if a in exclude or b in exclude:
            continue
        if emission(a, 0)[0] != emission(b, 0)[0]:
            continue
        exclude.update((a, b))
        cases.append((a, b))
        if len(cases) == n:
            return cases
    raise ValueError("insufficient unseen pairs")


def panels():
    # Disjoint initial controller-state/pilot records within this study.
    skip = {tuple(v[:10]) for v in OLD["withheld"][0]}
    skip.update(v[:10] for v in history()[1])
    return [sample_pairs(2525501 + j, 256, skip) for j in range(6)]


def truth(pair, route):
    # The actor is changed. Retain the original masked controller throughout.
    a, b = pair
    if a[9] != b[9]:
        raise ValueError("pilot changed")
    p = a[:8] + (0,)
    q = b[:8] + (0,)
    q = q[:5] + (p[5], q[6], p[7], 0)
    x = key(a)
    y = (key(b)[0], x[1], x[2])
    choice = loss = price = calls = tools = 0
    gains = 0
    for n, ev in enumerate(route, 1):
        p, d, (j, h) = step(x, p, ev)
        q, f, (l, r) = step(y, q, ev)
        if h != r or (n == 1 and l != j):
            raise ValueError("unpaired")
        if j != l:
            u, w = ev[1][j], ev[1][l]
            if d[1] - f[1] != w.loss - u.loss:
                raise ArithmeticError("moving comparator")
            choice = choice or n
            if u.loss != w.loss:
                loss = loss or n
            gains += u.loss - w.loss
            price += int(u.cycles != w.cycles)
            calls += int(u.calls != w.calls)
            tools += int(u.tools != w.tools)
    return (choice, loss, price, calls, tools, gains)


def outcomes(P, bank, cap, j, off):
    return [[truth(pair, r) for r in bank[cap, j, off]] for pair in P]


def analyze(cache):
    banks = {t: routes(restore(t, cache)) for t in TESTS}
    doc = replay41(banks)
    results = []
    for vs, (name, bank) in zip(panels(), banks.items()):
        s = Counter()
        for a, b in vs:
            for row in (truth((a, b), r) for r in bank[False, 23, False]):
                t, l = row[:2]
                s[str((a[8] == b[8], bool(t), bool(l)))] += 1
        print(name, s, flush=True)
        results.append(s)
    print(doc["groups"], doc["streams"])
    put(HOME / "history.json", dict(**doc, development=results))


if __name__ == "__main__":
    analyze(Path(sys.argv[1]))
