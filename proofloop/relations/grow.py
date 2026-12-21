"""Discover non-composing interventions. Keep history and test streams separate."""

from ..refine_compare import (
    NEW,
    replay,
    DESIGNS,
    MAP,
    e,
    step,
    query,
    SOURCES,
    splits,
    read,
    put,
)
from ..horizon.evolve import request
from ..summit.program import parse, run
from collections import Counter, defaultdict
from pathlib import Path
from itertools import product, combinations
from functools import lru_cache
import json, sys

ROOT = Path(__file__).resolve().parent
FIELDS = "x y a b t u c h program pilot job off".split()
BASE = (0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0)
LEVELS = (
    (1, 2),
    (1, 2),
    (1, 2, 8, 40),
    (1, 2, 8, 40),
    (0, 1),
    (0, 1),
    (0, 1),
    (0, 1),
    tuple(range(11)),
    (0, 1, 2),
    (0, 1),
    (0, 1),
)
CONTEXT = tuple(product((False, True), (14, 23), (False, True)))


def routes(groups):
    return {
        (cap, j, off): list(e.routes(e.bank(groups[int(off)], j, off, cap)))
        for cap, j, off in CONTEXT
    }


def old(groups):
    hist = Counter()
    starts = Counter()
    for (cap, j, off), bank in routes(groups).items():
        pool = [
            ("raw", (s, s, k), (0,) * 9, path) for s, k, _ in DESIGNS for path in bank
        ]
        pool.extend(splits(groups, j, off, cap))
        for tag, key, state, tail in pool:
            p = state
            for n, event in enumerate(tail):
                if query("+", key, p):
                    break
                if query("Y", key, p):
                    if key[0] != key[1] or state[8]:
                        raise ValueError("anchor changed")
                    z = state[:8] + (
                        SOURCES.index(key[0]),
                        key[2],
                        int(j == 23),
                        int(off),
                    )
                    starts[z] += 1
                    hist[(tag, n, len(set(MAP[str((j, off))])) == 1)] += 1
                    break
                p = step(key, p, event)[0]
    return hist, starts


def change(v, patch):
    r = list(v)
    for i, y in patch:
        r[i] = y
    return tuple(r)


def lattice(v, spec):
    # Full down-set of each experiment. No privileged pair of variables.
    for row in spec:
        edits = [(i, val) for i, val in row if v[i] != val]
        for size in range(len(edits) + 1):
            for subset in combinations(edits, size):
                yield change(v, subset)


def designs(text):
    raw = json.loads(text.strip().strip(chr(96)).removeprefix("json"))
    if not isinstance(raw, list) or len(raw) > 12:
        raise ValueError("size")
    for r in raw:
        if not 1 <= len(r) <= 5 or len(set(i for i, v in r)) != len(r):
            raise ValueError("axes")
        for i, v in r:
            if (
                type(i) != int
                or type(v) != int
                or not 0 <= i < 12
                or v not in LEVELS[i]
            ):
                raise ValueError("axis value")
    return raw


def challenge(v, bank, cap, u):
    s = SOURCES[v[8]]
    key = (s, s, v[9])
    j, off = (14, 23)[v[10]], bool(v[11])
    p = v[:8] + (0,)
    alias = len(set(MAP[str((j, off))])) == 1
    proved = alias or query("Y", key, p) or query("+", key, p)
    for t, event in enumerate(bank[cap, j, off][u], 1):
        p, d, actions = step(key, p, event)
        if any(d):
            if proved:
                raise ValueError("proof refuted")
            return -t
    return int(proved)


def grid(anchors, degree):
    return sorted(
        {
            z
            for v in anchors
            for ix in combinations(range(12), degree)
            for ys in product(*(LEVELS[i] for i in ix))
            for z in lattice(v, [list(zip(ix, ys))])
        }
    )


def support(v, z):
    return tuple((i, n) for i, n in enumerate(z) if v[i] != n)


def minimal(v, states, failed):
    # Require every strict subexperiment to be present and to pass independently.
    if v in failed:
        return []
    return [
        z
        for z in sorted(failed)
        if all(
            y in states and y not in failed
            for y in lattice(v, [support(v, z)])
            if y != z
        )
    ]


def matrix(points, bank, ids):
    return {
        v: tuple(challenge(v, bank, cap, u) for cap, u in ids) for v in sorted(points)
    }


def counts(obs):
    return dict(
        n=len(obs),
        cert=sum(min(r) > 0 for r in obs.values()),
        mixed=sum(min(r) < 0 <= max(r) for r in obs.values()),
        moving=sum(min(r) < 0 for r in obs.values()),
    )


def collisions(values, obs):
    # Two-sided contradictions. One representative retained per collided class.
    cells = defaultdict(dict)
    for v in sorted(obs):
        cells[values[v]].setdefault(min(obs[v]) < 0, v)
    pairs = [list(c.values()) for c in cells.values() if len(c) == 2]
    return len(cells), pairs


@lru_cache(None)
def compiled(src):
    return parse(src, "observe")


def observe(src, v):
    value = run(compiled(src), list(v))
    if type(value) not in (int, bool):
        raise ValueError("non scalar")
    return int(value)


def test(src, obs):
    try:
        values = {v: observe(src, v) for v in obs}
        classes, pairs = collisions(values, obs)
        return dict(
            classes=classes,
            collisions=len(pairs),
            example=pairs[:1],
            proposed=sum(x == 1 for x in values.values()),
            refuted=sum(values[v] == 1 and min(obs[v]) < 0 for v in obs),
        )
    except (
        SyntaxError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        ArithmeticError,
        AttributeError,
    ) as exc:
        return dict(error=type(exc).__name__)


def evolve(cache, folder=None):
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    archive = {} if folder else read(ROOT / "generation.json")
    data = [replay(cache, t) for t in NEW]
    hist = Counter()
    starts = Counter()
    for g in data:
        h, s = old(g)
        hist.update(h)
        starts.update(s)
    if sum(hist.values()) != 90 or starts[BASE] == 0:
        raise ValueError(hist)
    print(hist, starts, flush=True)
    anchors = sorted(starts)
    pool = set(anchors)
    feedback = ""
    rounds = []
    spec = []
    banks = list(map(routes, data))
    prefix = (
        "72 supposedly new certificates already follow from the router, 18 early ones reduce to one edited controller state. Old starting vectors and frequencies "
        + str(sorted(starts.items()))
        + ". Vector indices "
        + str(list(enumerate(FIELDS)))
        + ". x,y progress; a,b paid counts; t,u actor and masked clocks, c,h exit flags. job 0=14, 1=23, off=1 withdraw. Each stream starts in domain 0. Want no further ledger changes (live vs B loss and cycles, masked vs live loss); each program gets pilot allocation if its clock is 0 unless exited. Program index 1: "
        + SOURCES[1]
    )
    for i in range(4):
        name = "r" + str(i)
        question = (
            prefix
            + feedback
            + " Design counterfactual experiments to break accidental agreement. Output only JSON list of 6 experiments. Each experiment is a list of 2 to 5 distinct index and replacement pairs, e.g. [[[0,1],[6,1]]]. Allowed replacement values by index "
            + str(list(enumerate(LEVELS)))
            + ". We replay all subsets."
        )
        src = request(
            folder, archive, name + "plan", question, 24001 + i, 290, 0.38 + 0.09 * i
        )
        try:
            probes = designs(src)
        except (TypeError, IndexError, ValueError):
            probes = []
        new = {z for v in anchors for z in lattice(v, probes)} - pool
        spec += probes
        pool.update(new)
        bank = banks[i % 3]
        ids = [(False, i), (True, i)]
        obs = matrix(pool, bank, ids)
        failed = {v for v, r in obs.items() if min(r) < 0}
        mins = sorted(set(z for v in anchors for z in minimal(v, obs, failed)))
        evidence = (
            " Experimental counts "
            + str(counts(obs))
            + ". Minimal interventions with a changed ledger (full vectors) "
            + str(mins[:5])
            + ". Unchanged over this run "
            + str(sorted(pool - failed)[:3])
        )
        src = request(
            folder,
            archive,
            name + "obs",
            prefix
            + feedback
            + evidence
            + " Propose a falsifiable new observation and acceptance rule in one Python function def observe(v): returning 1 when you predict stability, 0 otherwise. v is a list of 12 integers as above. No imports, no text.",
            24101 + i,
            260,
            0.4 + i * 0.1,
        )
        result = test(src, obs)
        feedback = (
            evidence
            + ". Last rule "
            + src[:500]
            + " results "
            + str(result)
            + ". Seek a new failure."
        )
        log = dict(
            probes=probes,
            increment=len(new),
            newFailures=len(new & failed),
            minimal=len(mins),
            sample=mins[:3],
            tested=counts(obs),
            rule=result,
        )
        rounds.append(log)
        print(i, log, flush=True)
    # Enumerate all single and paired deviations as an independent control.
    baseline = set(grid(anchors, 2))
    points = baseline | pool
    pool_obs = {v: () for v in sorted(points)}
    ids = list(product((False, True), range(6)))
    for bank in banks:
        for v, r in matrix(points, bank, ids).items():
            pool_obs[v] += r
    failed = {v for v, r in pool_obs.items() if min(r) < 0}
    prime = [(v, z) for v in anchors for z in minimal(v, pool_obs, failed)]
    result = dict(
        history={str(k): v for k, v in hist.items()},
        anchors=anchors,
        rounds=rounds,
        development=counts(pool_obs),
        outsidePairs=len(pool - baseline),
        outsideMoved=len((pool - baseline) & failed),
        irreducible=Counter(len(support(v, z)) for v, z in prime),
        examples=[(v, z) for v, z in prime if len(support(v, z)) >= 2][:5],
        proposals=[
            test(x["text"], pool_obs) for k, x in archive.items() if k.endswith("obs")
        ],
        points=sorted(points),
    )
    put(ROOT / "generation.json", archive)
    put(ROOT / "experiments.json", result)
    print(result["development"], result["irreducible"], flush=True)


if __name__ == "__main__":
    evolve(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
