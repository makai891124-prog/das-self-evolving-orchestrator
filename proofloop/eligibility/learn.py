"""Induce a comparison relation and learn whom to challenge, using old traces only."""

import ast, sys
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from .propose import prior, ARMS, parse, run, read, put, HERE, plans
from .repair import correct


def truth(rows):
    # Harness provenance. A unit is an execution of a prescribed job, not a policy ID.
    for i, row in enumerate(rows):
        costs = [12, 15, 18]
        a = [
            i + 4,
            1 if i % 2 else -1,
            i + 17,
            i * 2,
            18,
            18,
            1,
            row["curves"]["own"][2],
            2 * i,
        ]
        b = a[:6] + [2, row["curves"]["knn"][2], 2 * i + 1]
        yield a, b, True
        yield a, a, True
        for slot in range(4):
            wrong = b.copy()
            wrong[slot] += 1
            yield a, wrong, False
        for end in costs[:-1]:
            for slot in (4, 5):
                x, y = a.copy(), b.copy()
                x[slot] = y[slot] = end
                yield a, y, False
                yield x, y, False


def relation(history, book):
    rows = list(truth([v[j] for v in book.values() for j in (0, 1)]))
    ranked = []
    for i, (s, _) in enumerate(history["match"]):
        try:
            f = parse(s, "match")
            err = sum(bool(run(f, a, b)) != t for a, b, t in rows)
            missed = sum(t and not run(f, a, b) for a, b, t in rows)
            ranked.append((missed, err, i))
        except (ValueError, TypeError, KeyError, IndexError, SyntaxError):
            pass
    _, err, index = min(ranked)
    # Search stronger predicates by binding subexpressions to observed values.
    f = parse(history["match"][index][0], "match")
    shared = sorted(
        {
            n.slice.value
            for n in ast.walk(f)
            if isinstance(n, ast.Subscript)
            and isinstance(n.slice, ast.Constant)
            and type(n.slice.value) == int
        }
    )
    remaining = [(a, b) for a, b, t in rows if not t and run(f, a, b)]
    if any(t and not run(f, a, b) for a, b, t in rows):
        raise ValueError("must recover cross-method comparisons")
    guards = []
    while remaining:
        choices = []
        for j in shared:
            vals = {a[j] for a, b, t in rows if t}
            if len(vals) == 1:
                v = next(iter(vals))
                choices.append(
                    (sum(a[j] != v or b[j] != v for a, b in remaining), j, v)
                )
        n, j, v = max(choices)
        if not n:
            raise ValueError("no separating condition")
        guards.append([j, v])
        remaining = [(a, b) for a, b in remaining if a[j] == b[j] == v]
    cfg = dict(
        text=history["match"][index][0],
        guards=guards,
        before=err,
        examples=len(rows),
        raw=ranked,
    )
    if any(eligible(cfg, a, b) != t or eligible(cfg, b, a) != t for a, b, t in rows):
        raise ValueError("bad relation")
    return cfg


@lru_cache(None)
def compiled(src, name):
    return parse(src, name)


def eligible(cfg, a, b):
    return all(a[i] == b[i] == v for i, v in cfg["guards"]) and bool(
        run(compiled(cfg["text"], "match"), a, b)
    )


def arm(r, k):
    return r["choices"].get(k, k)


def intervention(r, plan):
    source, replacement = plan[:2]
    current = arm(r, "on")
    return arm(r, replacement) if source in ("all", current) else current


def gain(book, plan, rival):
    return [
        sum(
            r["curves"][arm(r, rival)][2] - r["curves"][intervention(r, plan)][2]
            for r in rows
        )
        for rows in book.values()
    ]


def veto(rule, g):
    direction = -1 if rule["reflect"] else 1
    return (
        bool(run(compiled(rule["text"], "veto"), [direction * x for x in g]))
        != rule["reflect"]
    )


def strength(rule, g):
    f = compiled(rule["text"], "rival")
    val = run(f, g)
    return val - run(f, [-x for x in g]) if rule["contrast"] else val


def screen(history, book):
    vectors = {(a, b): gain(book, ["all", a], b) for a, b in permutations(ARMS, 2)}
    opponents = []
    rejections = []
    for name, field, run_rule in [
        ("veto", "reflect", veto),
        ("rival", "contrast", strength),
    ]:
        for i, (s, _) in enumerate(history[name]):
            for flip in [False, True]:
                cfg = dict(text=s, index=i, **{field: flip})
                try:
                    scores = [run_rule(cfg, x) for x in ([1] * 3, [0] * 4, [-1] * 6)]
                    if name == "veto" and scores != [False, True, True]:
                        continue
                    if name == "rival" and not scores[0] < scores[1] < scores[2]:
                        continue
                    good = bad = abstain = 0
                    for v in vectors.values():
                        for j, y in enumerate(v):
                            x = v[:j] + v[j + 1 :]
                            action = run_rule(cfg, x)
                            if action != run_rule(cfg, x[::-1]):
                                raise ValueError("order sensitive")
                            if name == "veto":
                                if action:
                                    abstain += 1
                                elif y > 0:
                                    good += 1
                                else:
                                    bad += 1
                            else:
                                if action == 0:
                                    abstain += 1
                                elif action * y < 0:
                                    good += 1
                                else:
                                    bad += 1
                    cfg.update(correct=good, wrong=bad, abstain=abstain)
                    (rejections if name == "veto" else opponents).append(cfg)
                except (
                    SyntaxError,
                    ValueError,
                    KeyError,
                    TypeError,
                    ZeroDivisionError,
                    IndexError,
                ):
                    continue

    def choose(pool):
        if not pool:
            raise ValueError("no plausible rule")
        return max(pool, key=lambda r: r["correct"] - r["wrong"])

    return dict(
        veto=choose(rejections),
        rival=choose(opponents),
        survived=[len(rejections), len(opponents)],
    )


def opponents(book, plan, judge):
    candidates = {}
    for arm_id in ARMS:
        if all(
            intervention(r, plan) == arm(r, arm_id)
            for rows in book.values()
            for r in rows
        ):
            continue
        g = gain(book, plan, arm_id)
        candidates[arm_id] = strength(judge["rival"], g)
    return sorted(candidates, key=lambda k: (-candidates[k], k))


def fit(folder):
    book, history = prior(folder)
    runs = correct(folder)
    rel = relation(runs, book)
    tests = sorted({p for _, r in runs["design"] for p in r.get("experiments", [])})
    stages = []
    for count in [6, 12, 18]:
        train = dict(list(book.items())[:count])
        rules = screen(runs, train)
        candidates = []
        for p in tests:
            if not any(
                intervention(r, p) != arm(r, "on")
                for rows in train.values()
                for r in rows
            ):
                continue
            hard = opponents(train, p, rules)[0]
            controls = list(dict.fromkeys([p[2], hard, "on"]))
            effects = {k: gain(train, p, k) for k in controls}
            rejected = [k for k, g in effects.items() if veto(rules["veto"], g)]
            floor = min(sum(g) for g in effects.values())
            candidates.append(
                dict(
                    plan=p,
                    adaptive=hard,
                    controls=controls,
                    refuted_by=rejected,
                    floor=floor,
                )
            )
        best = max(candidates, key=lambda c: (not c["refuted_by"], c["floor"]))
        stages.append(
            dict(domains=count, rules=rules, experiments=candidates, nominee=best)
        )
    return dict(history=history, relation=rel, stages=stages)


if __name__ == "__main__":
    result = fit(Path(sys.argv[1]))
    put(HERE / "trained.json", result)
    print(result["relation"])
    for stage in result["stages"]:
        print(stage["nominee"], stage["rules"]["survived"])
