"""Refine the alphabet by compiling the actual solver routing tables.

Run this extension outside the frozen v21 modules. First three cohorts
are now development data. Freeze this compiler before a new test cohort.
"""

from .reach import blind
from .reach.transfer import *
from .reach.abstract import future, blank_future
from .consequence.meter import PAST
from .boundary.experiment import route as dispatch
from functools import lru_cache
from itertools import product
from hashlib import sha256
from unittest.mock import patch

R4 = {"VA": ("MASS", 137, 0), "Rabbit": ("MASS", 60, -1), "cane": ("boot", 180, -1)}
S4 = {"anes96": "anes96", "spector": "spector"}
P4 = {"678_visualizing_environmental": 111}


def router_cells():
    stage = read(PAST / "trained.json")["stages"][3]
    cuts = {}

    def collect(tree):
        if isinstance(tree, list):
            key, n, left, right = tree
            if type(n) != int:
                raise ValueError("threshold")
            cuts.setdefault(key, set()).add(n)
            collect(left)
            collect(right)

    for name in ("on", "off"):
        collect(stage[name]["tree"])
    # A threshold itself represents the interval ending there. One last
    # representative is needed for the open ray above the largest cut.
    values = [sorted(v) + [max(v) + 1] for v in cuts.values()]
    points = []
    for z in product(*values):
        features = dict(zip(cuts, z))
        pair = [dispatch(stage, features, enabled) for enabled in (True, False)]
        points.append([features, pair])
    return points


def resources(actions, k):
    # Preserve solver identities and number of paid calls, including duplicates.
    return tuple(sorted([actions[0]] * k + [actions[1]] * (6 - k)))


def quotient(job, off, pairs):
    resolved = [e.resolve([*pair, {}], job, off) for pair in pairs]
    signatures = [tuple(resources(pair, k) for pair in resolved) for k in range(7)]
    return [signatures.index(s) for s in signatures]


def infer():
    points = router_cells()
    real = [p for _, p in points]
    independent = list(product(*[sorted(set(v)) for v in zip(*real)]))
    cohorts = {}
    for tag in ("r", "s", "p"):
        d = read(HERE / (tag + ".json"))
        cohorts[tag] = {}
        for j, off in product((14, 23), (False, True)):
            v = d["tests"]["calls"]["off" if off else "on"][str(j)]
            cohorts[tag][str((j, off))] = dict(
                unknown=sum(r["joint"] is None for r in v["original"]["rows"]),
                changes=sum(r["old_mask"]["moves"] for r in v["splice"]["rows"]),
                shadow_shift=sum(
                    bool(r["old_mask"]["later"]) for r in v["splice"]["rows"]
                ),
            )
    proposals = []
    for label, cells in (("independent", independent), ("shared", real)):
        maps = {
            str((j, w)): quotient(job, w, cells)
            for j, job in enumerate(e.JOBS)
            for w in [False, True]
        }
        proposals.append(
            dict(
                label=label,
                cells=cells,
                maps=maps,
                sizes=Counter(len(set(v)) for v in maps.values()),
            )
        )
    # Choose the strongest refinement covering every router cell.
    valid = [v for v in proposals if all(p in v["cells"] for p in real)]
    chosen = min(valid, key=lambda z: sum(len(set(v)) for v in z["maps"].values()))
    return dict(
        points=points,
        training=cohorts,
        proposals=proposals,
        choice=chosen["label"],
        maps=chosen["maps"],
    )


def project(mask, mapping):
    return tuple(
        (tuple(sorted({mapping[i] for i in a})), tuple(sorted({mapping[i] for i in b})))
        for a, b in mask
    )


def issued(program, reference, path, mapping, test):
    # Before the pilot, allow all action identifiers. Then only use observed states.
    full = tuple(range(7))
    found = [None] * 3
    legacy = None

    def enter(t, mask):
        for m, v in enumerate(test(project(mask, mapping))):
            if v and found[m] is None:
                found[m] = t

    enter(0, ((full, full),))
    actual = list(states(path, program, 0))
    shadow = actual if program == reference else list(states(path, reference, 0))
    residuals = []
    tools = loss = calls = cycles = 0
    for r, z in zip(actual, shadow):
        _, _, closed, _, v, t, d, main, base, _ = r
        tools += main.tools
        calls += main.calls
        loss += main.loss
        cycles += main.cycles
        change = delta(main, base, z[-1])
        for m, c in enumerate(change):
            if c and found[m] is not None:
                raise ValueError("refuted invariant")
        residuals.append(change)
        if t < len(path):
            if closed and z[3] and legacy is None:
                legacy = t
            enter(
                t,
                tuple(
                    zip(
                        future(program, closed, v, t, d, 0),
                        blank_future(reference, z[3], t, d, 0),
                    )
                ),
            )
    joint = max(found) if None not in found else None
    return dict(
        partial=found,
        joint=joint,
        legacy=legacy,
        loss=loss,
        tools=tools,
        calls=calls,
        cycles=cycles,
        totals=list(map(sum, zip(*residuals))),
        last=[
            max([i + 1 for i, r in enumerate(residuals) if r[m]] or [0])
            for m in range(3)
        ],
    )


def seal():
    if blind.seal() != read(HERE / "lock.json"):
        raise ValueError("changed v21")
    files = [Path(__file__), PAST / "trained.json"] + [
        HERE / (k + ".json") for k in ["lock", "context", "r", "s", "p"]
    ]
    return {
        p.relative_to(HERE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in files
    }


def confirm(cache):
    if seal() != read(HERE / "context_lock.json"):
        raise ValueError("protocol")
    cache.mkdir(parents=True, exist_ok=True)
    path = HERE / "confirmation.json"
    known = read(path) if path.exists() else {}
    material = read(HERE / "context.json")
    if json.loads(json.dumps(infer())) != material:
        raise ValueError("compiler drift")
    banks = [{}, {}]
    sources = {}
    timing = {}
    with patch.dict(blind.R, R4), patch.dict(blind.P, P4), patch.dict(blind.S, S4):
        for i, k in enumerate([*R4, *S4, *P4]):
            data, pin, target = blind.acquire(
                k, cache, known.get("sources", {}).get(k, {}).get("sha")
            )
            seed = 21978401 + i * 100
            local = blind.previous.without_tools(data, seed)
            full, stats = blind.previous.replay(data, seed)
            if local != [[a, b, {j: v[j] for j in e.LOCAL}] for a, b, v in full]:
                raise ValueError("withdrawal")
            for a, b, _ in full:
                if [a, b] not in [p for z, p in material["points"]]:
                    raise ValueError("uncovered route")
            sources[k] = dict(
                sha=pin,
                shape=list(data[0].shape),
                target=target,
                trace=e.hash_of(full),
                isolated=e.hash_of(local),
            )
            timing[k] = known.get("telemetry", {}).get(k, stats)
            for g, rows in zip(banks, [full, local]):
                g[k] = dict(rows=rows, telemetry=timing[k])
            (cache / (k + ".json")).write_text(
                json.dumps(dict(rows=full, telemetry=stats))
            )
            print(k, target, data[0].shape, flush=True)
    relation, pool, test = bundle()
    main = programs()[0][1]
    change = read(HERE / "surgery.json")["source"]
    scores = {}
    before = {}
    for cap in (False, True):
        label = "work" if cap else "calls"
        scores[label] = {}
        before[label] = {
            k: blind.previous.fixed(banks[0], k, False, cap)
            for k in ("random", "knn", "field4", "both", "own")
        }
        for j, off in product(range(len(e.JOBS)), (False, True)):
            g = banks[int(off)]
            mapping = material["maps"][str((j, off))]
            alternatives = {"old": (main, main)}
            if j in (14, 23):
                alternatives.update(new=(change, change), fixed_shadow=(change, main))
            result = {name: [] for name in alternatives}
            blocks = e.bank(g, j, off, cap)
            for route in e.routes(blocks):
                for name, (a, b) in alternatives.items():
                    r = issued(a, b, route, mapping, test)
                    if off and r["tools"] or not cap and r["calls"] != 2304:
                        raise ValueError("resource")
                    if cap and r["cycles"] > sum(
                        384 * v["actions"]["field4"][2] for v in timing.values()
                    ):
                        raise ValueError("cycle cap")
                    result[name].append(r)
            scores[label][str((j, off))] = result
    put(
        path,
        dict(
            sources=sources,
            telemetry=timing,
            scores=scores,
            fixed=before,
            original_cohort=blind.cohort(*banks, (relation, pool, test)),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        d = infer()
        print(d["points"], [(v["label"], v["sizes"]) for v in d["proposals"]])
        print([k for k, v in d["maps"].items() if len(set(v)) == 1])
        put(HERE / "context.json", d)
        put(HERE / "context_lock.json", seal())
    else:
        confirm(Path(sys.argv[1]))
