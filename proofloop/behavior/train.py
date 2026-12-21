"""Search for a small falsifying sub-menu using observed action disagreements."""

from .menu import *


def encode(w):
    a, b = w["seq"]
    return sum(1 << i for i, (s, t) in enumerate(zip(a, b)) if s != t)


def cover(masks):
    keys = list(actions())
    columns = [
        sum(1 << j for j, m in enumerate(masks) if m >> i & 1) for i in range(len(keys))
    ]
    goal = sum(1 << j for j, m in enumerate(masks) if m)
    # Greedily order experiments by residual disagreements.
    rest = goal
    seq = []
    while rest:
        k = max(range(len(keys)), key=lambda i: (columns[i] & rest).bit_count())
        rest &= ~columns[k]
        seq.append(keys[k])
    for d in range(len(seq) + 1):
        ok = []
        for ids in combinations(range(len(keys)), d):
            union = 0
            for i in ids:
                union |= columns[i]
            if union == goal:
                ok.append([keys[i] for i in ids])
        if ok:
            break
    sort = seq + [k for k in keys if k not in seq]
    small = sorted(ok[0], key=sort.index)
    return dict(
        order=sort,
        subset=small,
        alternatives=len(ok),
        n=len(masks),
        distinct=goal.bit_count(),
        hits=[m.bit_count() for m in columns],
    )


def select(tag, cache):
    f = policies()[0]
    evidence = defaultdict(list)
    for family, u, h, series, _ in v34.fresh(tag, 0, False, cache):
        p = play(f, h, None, 0, False)[0]
        for group in series:
            r = group[0]
            a = v34.plan(v34.prefix(r, p))["v31"]
            base = apply(f, r, p, a, "stay")
            for k in models("change"):
                evidence[k].append(diff(apply(f, r, p, a, k), base))
    return {k: v34.old.count(v) for k, v in evidence.items()}


def train(cache):
    result = transfer(cache)
    fitness = Counter()
    masks = []
    for tag in TAGS:
        row = result[tag]
        row["policy"] = select(tag, cache)
        for k, (w, l, t) in row["policy"].items():
            fitness[k] += w - l
        by_rule = defaultdict(Counter)
        for loc, w in oldcases(tag, cache, 0, False, row["selected"]):
            m = encode(w)
            masks.append(m)
            for name, fn in models("equal").items():
                a, b = w["seq"]
                yes = equal(fn, a, b)
                by_rule[name].update(
                    yes=int(yes),
                    false=int(yes and bool(m)),
                    miss=int(not yes and not m),
                )
        row["rules"] = by_rule
        print(tag, row["selected"], row["policy"], flush=True)
    rule = min(
        models("equal"),
        key=lambda k: sum(
            (v["rules"][k]["false"] + v["rules"][k]["miss"]) for v in result.values()
        ),
    )
    # Only use short-circuit or reordering when the generated relation is literal list equality.
    if ast.unparse(models("equal")[rule].body[0]) != "return A == B":
        raise ValueError("cannot reorder")
    chosen = dict(
        by_domain=result,
        menu=cover(masks),
        solver=max(fitness, key=fitness.get),
        development=fitness,
        rule=rule,
    )
    print(chosen["menu"], chosen["solver"], rule)
    put(ROOT / "choice.json", chosen)


if __name__ == "__main__":
    train(Path(sys.argv[1]))
