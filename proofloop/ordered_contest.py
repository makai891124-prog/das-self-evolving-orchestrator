"""After the original guard failed, keep both schedules and learn finer action classes.
The first contest stays frozen. No exception is ignored during its reproduction."""

from .contest.blind import *
from itertools import permutations
from functools import lru_cache
from collections import defaultdict
from unittest.mock import patch

HERE = BASE.parent / "order_study"
FRESH = {
    "drc": dict(
        acidiq=180, auxins=150, etmotc=57, germination=192, glymet=113, spinach=105
    ),
    "nlme": dict(
        Dialyzer=140,
        Earthquake=182,
        MathAchSchool=160,
        Nitrendipene=89,
        Phenobarb=744,
        Wheat2=224,
    ),
}


def tables(cache, spec, known):
    cache.mkdir(exist_ok=True, parents=True)
    meta = {}
    data = {}
    for package, d in spec.items():
        with patch.dict(source.R, {k: (package, n, -1) for k, n in d.items()}):
            for k in d:
                h = known.get(k, {}).get("sha")
                try:
                    xy, sha, target = source.acquire(k, cache, h)
                except ValueError as ex:
                    if "not enough complete columns" not in str(ex):
                        raise
                    meta[k] = dict(
                        skip=str(ex),
                        sha=sha256((cache / (k + ".csv")).read_bytes()).hexdigest(),
                    )
                    continue
                data[k] = xy
                meta[k] = dict(sha=sha, shape=xy[0].shape, target=target)
    return meta, data


def first(obj, design, rev):
    # Use the same reset and solver interface as the frozen reader.
    obj.reset()
    points, delta, far = design
    purchases = [obj.buy(x) for x in points]
    start = [v for v, x in purchases]
    arms = obj.arms(purchases[start.index(min(start))][1], delta, far)
    if rev:
        arms = arms[::-1]
    purchases.extend(obj.buy(arm[0]) for arm in arms)
    logs = [[0, scaled(start, min(min(start), v))] for v, x in purchases[len(start) :]]
    group = key(features((0,) * 5, *logs), OLD[True]["axes"])
    return purchases, arms, group


def expand_words(arms, n):
    # Take the alphabet at runtime, retain the entire order until replay
    # shows which paths select the same rows. No split menu.
    return list(product(range(len(arms)), repeat=n))


def variants(n):
    # All orderings of the proposed actions. The expression pool is read
    # from the previous round, not designed for the new tasks.
    out = {}
    for name in ("model", "bare"):
        for pi in permutations(range(n)):
            out[name + "." + "".join(map(str, pi))] = [VAR[name][j] for j in pi]
    return out


def routes(obj, design, rev):
    prefix, arms, group = first(obj, design, rev)
    if group != DIAG["label"]:
        return None
    n = sum(DIAG["challenge"])
    start = set(obj.used)
    ordered = sorted(prefix, key=lambda z: z[0])
    X = [x for y, x in ordered]

    @lru_cache(None)
    def extend(w):
        if not w:
            return (frozenset(start), min(y for y, x in prefix))
        state, loss = extend(w[:-1])
        obj.used = set(state)
        a = w[-1]
        if isinstance(a, int):
            q = arms[a][w.count(a)]
        else:
            q = point(a, X)
        z, _ = obj.buy(q)
        return frozenset(obj.used), min(loss, z)

    result = {}
    classes = defaultdict(dict)
    for w in expand_words(arms, n):
        ids, c = extend(w)
        if len(ids) != 18:
            raise AssertionError("cost")
        name = "".join(map(str, w))
        result[name] = c
        classes[tuple(w.count(i) for i in range(len(arms)))][name] = (sorted(ids), c)
    for name, plan in variants(n).items():
        w = tuple(tuple(map(tuple, q)) for q in plan)
        ids, c = extend(w)
        if len(ids) != 18:
            raise AssertionError("budget")
        result[name] = c
    witness = None
    for hist, members in classes.items():
        if len(set(row[1] for row in members.values())) > 1:
            for a, b in combinations(sorted(members), 2):
                x, u = members[a]
                y, v = members[b]
                if u != v:
                    witness = dict(
                        counts=hist,
                        schedules=[a, b],
                        values=[u, v],
                        changed=sorted(set(x) ^ set(y)),
                    )
                    break
            if witness:
                break
    return result, witness


def select(rows):
    # Keep a member of each empirical equivalence class. Condense aliases on
    # development data only. Winners are selected by whole-table mean.
    names = list(rows[0][1])
    groups = {}
    for name in names:
        values = tuple(s[name] for k, s in rows)
        groups.setdefault(values, []).append(name)
    ranks = []
    for values, members in groups.items():
        v = defaultdict(list)
        for (k, _), z in zip(rows, values):
            v[k].append(z)
        ranks.append((mean(mean(t) for t in v.values()), members))
    ranks.sort()
    return dict(
        raw=len(names),
        distinct=len(ranks),
        winner=ranks[0][1][0],
        classes=[[round(z, 9), g] for z, g in ranks],
    )


def study(data, off, test, previous=None):
    units = {}
    collector = []
    violations = []
    clashes = []
    active = []
    if previous:
        chosen = previous["winner"]
    for i, (name, xy) in enumerate(data.items()):
        group = []
        for sign, s in product((1, -1), range(10)):
            task = Table(xy, sign)
            design = choices(
                task.X.shape[1],
                (2730000 if test else 2700000) + i * 10000 + (sign + 1) * 100 + s,
                off,
            )
            for r in (False, True):
                scores = {}
                for method in (
                    "original",
                    "equal",
                    "peer",
                    "near",
                    "far",
                    "chosen",
                    "model",
                    "shift",
                    "unconditional",
                ):
                    y, q, _ = solve(method, task, r, off, design)
                    scores[method] = y
                block = routes(task, design, r)
                if block:
                    out, example = block
                    if (
                        out["0011"] != scores["peer"]
                        or out["bare.0123"] != scores["chosen"]
                        or out["model.0123"] != scores["model"]
                    ):
                        raise ValueError("changed previous actions")
                    if example:
                        clashes.append([name, sign, s, r, example])
                    if scores["peer"] != scores["equal"]:
                        # Preserve and reproduce the original exception.
                        try:
                            evaluate(task, off, design, r)
                        except ValueError as e:
                            if str(e) != "schedule equivalence":
                                raise
                        else:
                            raise AssertionError("lost counterexample")
                        violations.append(
                            [name, sign, s, r, scores["peer"], scores["equal"]]
                        )
                    collector.append((name, out))
                if previous:
                    scores["ordered"] = out[chosen] if block else scores["original"]
                group.append(scores)
                if block:
                    active.append(scores)
        units[name] = group

    def means(g):
        return {k: round(mean(r[k] for r in g), 9) for k in g[0]}

    res = dict(
        all=means(sum(units.values(), [])),
        triggered=means(active),
        cases=len(active),
        tables={k: means(g) for k, g in units.items()},
        failed=violations,
        conflicts=len(clashes),
        examples=clashes[:4],
    )
    if not previous:
        res["evolution"] = select(collector)
    else:
        # Check whether equivalences learned from the old receipts survive.
        res["refuted_classes"] = sum(
            any(len({r[k] for k in names}) > 1 for _, r in collector)
            for z, names in previous["classes"]
        )
    return res


def seal2():
    if lock() != read(BASE / "lock.json"):
        raise ValueError("ancestor")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in [Path(__file__), HERE / "training.json", BASE / "lock.json"]
    }


def campaign2(test, cache):
    HERE.mkdir(exist_ok=True)
    if test and seal2() != read(HERE / "sealed.json"):
        raise ValueError("frozen")
    target = HERE / ("transfer.json" if test else "training.json")
    prior = read(HERE / "training.json") if test else None
    meta, g = tables(
        cache,
        FRESH if test else TABLES,
        read(target)["sources"] if target.exists() else {},
    )
    result = dict(sources=meta)
    for off in (False, True):
        w = study(g, off, test, prior[str(off)]["evolution"] if test else None)
        result[str(off)] = w
        print(
            test,
            off,
            len(g),
            w["cases"],
            w["conflicts"],
            len(w["failed"]),
            w["all"],
            w.get("evolution", {}).get("winner"),
            flush=True,
        )
    put(target, result)
    if not test:
        put(HERE / "sealed.json", seal2())


if __name__ == "__main__":
    if sys.argv[1] not in ("train", "test"):
        raise ValueError("phase")
    campaign2(sys.argv[1] == "test", Path(sys.argv[2]))
