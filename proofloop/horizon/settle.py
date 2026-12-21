"""Offline audit of commitments. Never supplies hidden values to the live actor."""

from .evolve import *
from .revision import programs
from collections import defaultdict


def sign(n):
    return (n > 0) - (n < 0)


def record(route, s, k, alt):
    main = balance(act(route, s, k))
    blank = balance(act(route, s, k, blank=True))
    fresh = balance(act(route, s, k, reset=True))
    contrast = balance(act(route, s, alt))

    def against(other):
        return [x - y for x, y in zip(main["g"], other["g"])]

    g = main["g"]
    channels = dict(
        net=g,
        after_pilot=main["m"],
        information=against(blank),
        retention=against(fresh),
        exposure=against(contrast),
        work=main["c"],
        entry=[
            v if not i or route[i - 1][0] != d else 0
            for i, ((d, _), v) in enumerate(zip(route, g))
        ],
        loss=[min(0, v) for v in g],
        step=[sign(v) for v in g],
        switch=[
            int(i > 0 and a != main["actions"][i - 1])
            for i, a in enumerate(main["actions"])
        ],
    )
    # Efficient prefixes, with no peeking even to normalize by stream length.
    prefix = []
    total = dict.fromkeys(channels, 0)
    for i in range(len(g)):
        for name, row in channels.items():
            total[name] += row[i]
        z = {name: sign(x) for name, x in total.items()}
        z["retired"] = int(main["stop"] is not None and main["stop"] <= i)
        z["blank_retired"] = int(blank["stop"] is not None and blank["stop"] <= i)
        prefix.append(prefix[-1] if prefix and prefix[-1] == z else z)
    return dict(
        prefix=prefix,
        totals=total,
        receipt=main,
        blank=blank["loss"],
        reset=fresh["loss"],
        alternative=contrast["loss"],
    )


TARGETS = ("net", "information", "work")


def truth(row):
    return tuple(sign(row["totals"][k]) for k in TARGETS)


def key(z, scope):
    return tuple(z[k] for k in scope)


def catalogue(rows, scope):
    # Each collection is one source of corroboration irrespective of rotation count.
    book = defaultdict(set)
    for row in rows:
        label = truth(row)
        last = None
        for z in row["prefix"][:-1]:
            if z is last:
                continue
            last = z
            book[key(z, scope)].add(label)
    return book


def first(row, scope, books):
    last = None
    for i, z in enumerate(row["prefix"][:-1], 1):
        if z is last:
            continue
        last = z
        state = key(z, scope)
        codes = [b.get(state) for b in books]
        if all(codes):
            answers = set.union(*codes)
            if len(answers) == 1:
                return i, next(iter(answers))
    return None, None


def score(rows, scope, books):
    settled = correct = errors = saved = 0
    trace = []
    for row in rows:
        i, pred = first(row, scope, books)
        if pred is not None:
            settled += 1
            if pred == truth(row):
                correct += 1
                saved += len(row["prefix"]) - i
            else:
                errors += 1
        trace.append([i, pred, truth(row)])
    return dict(settled=settled, right=correct, wrong=errors, lead=saved, trace=trace)


def fit(groups):
    features = list(groups[0][0]["prefix"][0])
    scores = []
    # Each aspect can be certified separately. Fit the *joint* three-sign forecast here.
    for n in range(1, 4):
        for scope in combinations(features, n):
            books = [catalogue(rows, scope) for rows in groups]
            scores.append(
                (
                    scope,
                    [
                        score(rows, scope, books[:i] + books[i + 1 :])
                        for i, rows in enumerate(groups)
                    ],
                )
            )

    def rank(x):
        scope, results = x
        return (
            sum(e["wrong"] for e in results),
            -sum(e["right"] for e in results),
            -sum(e["lead"] for e in results),
            len(scope),
        )

    scored = sorted(scores, key=rank)
    scope, result = scored[0]
    return dict(scope=scope, cv=result, sweep=[[s, rank((s, r))] for s, r in scored])


def compact(row):
    g = row["receipt"]["g"]
    running = 0
    positive = []
    for i, x in enumerate(g, 1):
        running += x
        positive.append(running > 0)
    last_negative = max([0] + [i for i, ok in enumerate(positive, 1) if not ok])
    r = row["totals"]
    return dict(
        **row["receipt"],
        totals=r,
        blank=row["blank"],
        reset=row["reset"],
        alternative=row["alternative"],
        first_return=positive.index(True) + 1 if any(positive) else None,
        sustained=last_negative + 1 if last_negative < len(g) else None,
        reversal=any(positive) and not positive[-1],
        late_gain=g[0] < 0
        and running > 0
        and r["information"] > 0
        and r["after_pilot"] > 0,
        censored=not positive[-1]
    )


def telescope(groups):
    # Challenge the same accounting procedure with *all* admissible designs.
    (label, *frozen), proposals = programs()
    history = [[record(r, *p) for r in streams(g) for p in proposals] for g in groups]
    choice = fit(history)
    scope = choice["scope"]
    # Persist observed states only, a new prefix must have support in every collection.
    books = [catalogue(rows, scope) for rows in history]
    keys = set.intersection(*(set(b) for b in books))
    lookup = []
    for k in sorted(keys):
        outcomes = set.union(*(b[k] for b in books))
        if len(outcomes) == 1:
            lookup.append([k, next(iter(outcomes))])
    diagnostics = []
    for rows in history:
        out = []
        for name in rows[0]["totals"]:
            # How often would deleting this receipt channel flip a positive claim?
            if name in ("work", "switch", "step", "net"):
                continue
            out.append(
                [
                    name,
                    sum(
                        sign(r["totals"]["net"])
                        != sign(r["totals"]["net"] - r["totals"][name])
                        for r in rows
                    ),
                ]
            )
        diagnostics.append(
            dict(
                n=len(rows),
                ablations=out,
                reversal=sum(compact(r)["reversal"] for r in rows),
                late=sum(compact(r)["late_gain"] for r in rows),
            )
        )
    return dict(
        actor=label,
        k=frozen[1],
        other=frozen[2],
        **choice,
        lookup=lookup,
        diagnostics=diagnostics
    )


def certify(rows, model):
    lookup = {tuple(k): {tuple(v)} for k, v in model["lookup"]}
    return score(rows, model["scope"], [lookup])


if __name__ == "__main__":
    x = telescope(old(Path(sys.argv[1])))
    print(x["scope"], x["lookup"], x["sweep"][:3], x["diagnostics"])
    put(ROOT / "audit.json", x)
