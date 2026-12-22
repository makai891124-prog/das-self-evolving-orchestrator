"""Learn short, universal obstruction clauses over v39 binary truth tables."""

from ..joint.blind import *
from ..joint import blind as j39
from ..binary39 import analyze
from .. import review39

HOME40 = Path(__file__).parent
LIVE40 = RECEIPTS.parent / "moves-v40"


def holes():
    data = read(SRC / "binary39.json")
    table = data["classes"]
    active = data["deployed"]
    names = sorted(table[0])
    blocked = {}
    for key in names:
        desired = int(key[0] == "-")
        possible = [
            i
            for i, t in enumerate(table)
            if (t[key]["positive"] if desired else 2001 - t[key]["positive"])
        ]
        if not set(active).intersection(possible):
            blocked[key] = possible

    def matches(pattern):
        return {k for k in names if all(p == "*" or p == v for p, v in zip(pattern, k))}

    clauses = []
    for p in sorted(
        map("".join, product("*+-", repeat=len(names[0]))), key=lambda p: -p.count("*")
    ):
        if matches(p) <= set(blocked) and not any(
            matches(p) <= matches(q) for q in clauses
        ):
            clauses.append(p)
    # Find a minimal set of older discarded labels that would remove the discovered obstruction.
    repair = next(
        q
        for n in range(len(table) + 1)
        for q in combinations(range(len(table)), n)
        if all(set(v).intersection(q) for v in blocked.values() if v)
    )
    results = read(SRC / "review39.json")["native"]["overall"]
    return dict(
        size=len(data["labels"]),
        distinct=len(table),
        holes=blocked,
        clauses=clauses,
        impossible_in_entire_bank=[k for k, v in blocked.items() if not v],
        minimal_extra_for_repairable=list(repair),
        recovered=[s for s, v in data["labels"].items() if v in repair],
        local=results["paired"]["local"],
        ceiling=read(SRC / "witness39.json")["totals"]["0"]["fixed_local"],
        sampled=results["cost"]["extra"],
        reverted=results["cost"]["fallback"],
    )


def facts40():
    d = holes()
    return (
        "The previous optimizer tried %d arithmetic programs but there were only %d binary behaviors. The active two generated duplicate points %d/%d times. Versus a simple local change wins losses ties %s, even hindsight %s. The computer discovered these input sign patterns (incumbent, other high point, last query) where neither can change incumbent sign for ANY random integer, * is wildcard: %s. Values are clipped integers [-1000,1000], binary is sign >=0. Even a successful step can remove better next steps."
        % (
            d["size"],
            d["distinct"],
            d["reverted"],
            d["sampled"],
            d["local"],
            d["ceiling"],
            d["clauses"],
        )
    )


def run(live):
    assert j39.freeze() == read(ROOT / "freeze.json")
    assert analyze() == read(SRC / "binary39.json")
    assert review39.review() == read(SRC / "review39.json")
    put(HOME40 / "gaps.json", holes())
    tasks = [
        "Invent a reusable primitive for a small program language to escape these holes. Describe algorithm and parameters, not a reward.",
        "How to discover which combinations of coordinates cannot be changed in one query? Suggest a short falsifying test.",
        "Invent a reusable operator that learns WHEN to change behavior from the list of past loss ranks. No future information.",
        "For a continuous vector search, suggest a precise primitive that can beat dense uniform local noise within 18 steps.",
    ]

    def local(p):
        return read(
            Path("state/audit/remote40/assets.json")
            if p == Path("state/audit/remote32/assets.json")
            else p
        )

    print(facts40(), flush=True)
    with override.multiple(
        v36ask.advice.prior,
        ROOT32=HOME40,
        LIVE=LIVE40,
        FACTS=facts40(),
        QUESTIONS=tasks,
        read=local,
    ):
        v36ask.advice.prior.adviser(live)


if __name__ == "__main__":
    run(len(sys.argv) > 1)
