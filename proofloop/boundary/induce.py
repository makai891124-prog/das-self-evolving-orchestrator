"""Try bounded source mutations on failed list-producing programs."""

import ast, copy
from .repair import repair
from .lab import grade
from ..summit.program import parse, run


def variants(source):
    expr = parse(source, "mass")
    for n in ast.walk(expr):
        if not isinstance(n, ast.ListComp) or len(n.generators) != 1:
            continue
        for drop in [False, True]:
            for offset in [0, 1, 5, 10]:
                trial = copy.deepcopy(expr)
                for e in ast.walk(trial):
                    if isinstance(e, ast.ListComp):
                        if drop:
                            e.generators[0].ifs = []
                        if offset:
                            e.elt = ast.BinOp(e.elt, ast.Add(), ast.Constant(offset))
                yield ast.unparse(ast.fix_missing_locations(trial))


def programs():
    h = repair()
    keys = {
        k: max(range(len(rows)), key=lambda i: rows[i][0])
        for k, rows in h.items()
        if k != "mass"
    }
    sources = {k: h[k][j][2] for k, j in keys.items()}
    trials = {}
    for i, (ok, _, src) in enumerate(h["mass"]):
        try:
            for text in [src, *variants(src)]:
                if text in trials:
                    continue
                try:
                    score, _ = grade("mass", text)
                    for loss in [0, 50, 100]:
                        w = run(parse(text, "mass"), [loss] * 12)
                        if min(w) <= 0 or len(set(w)) != 1:
                            score = -1
                except Exception:
                    score = -1
                trials[text] = (score, i)
        except Exception:
            continue
    best = max(trials, key=lambda s: (trials[s][0], -len(s)))
    if trials[best][0] <= 0:
        raise ValueError("no admissible mass")
    keys["mass"] = trials[best][1]
    sources["mass"] = best
    return dict(
        sources=sources,
        rounds=keys,
        mutations=len(trials),
        success=sum(x[0] > 0 for x in trials.values()),
        diagnostic={k: [r[0] for r in v] for k, v in h.items()},
    )


if __name__ == "__main__":
    result = programs()
    print(result["rounds"], result["sources"]["mass"])
