"""Bounded counterfactual program selection, using a mutation alphabet from the submitted moving expression."""

from .pivot import *
from copy import deepcopy


def mutate(src):
    fn = decode(src, "move")
    for i, node in enumerate(ast.walk(fn)):

        def copy():
            f = deepcopy(fn)
            return f, list(ast.walk(f))[i]

        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            for v in fn.args.args[:4]:
                f, a = copy()
                a.value.id = v.arg
                yield ast.unparse(f)
        if isinstance(node, ast.BinOp) and type(node.op) in (ast.Add, ast.Sub):
            for op in (ast.Add, ast.Sub):
                f, a = copy()
                a.op = op()
                yield ast.unparse(f)
        if type(node) == ast.Constant and type(node.value) == int and node.value > 0:
            for x in (node.value + 1, node.value * 2, max(1, node.value - 1)):
                f, a = copy()
                a.value = x
                yield ast.unparse(f)


def fitness(data):
    r = data["metrics"]
    return (
        r["net"] + r["feedback"] + r["random"],
        min(data["domains"].values()),
        r["improvements"],
        -r["fallback"],
    )


def evolve():
    programs = read(ROOT / "programs.json")
    catalog = list(development())
    results = {}
    rounds = []
    parent = ast.unparse(decode(programs["move0"]["text"], "move"))
    for j in range(4):
        batch = sorted(set(mutate(parent)) | {parent})
        trials = []
        for v in batch:
            if v not in results:
                results[v] = probe(decode(v, "move"), catalog)
            trials.append(v)
        winner = max(trials, key=lambda v: fitness(results[v]))
        rounds.append(dict(parent=parent, winner=winner, trials=trials))
        print(j, len(results), fitness(results[winner]), winner, flush=True)
        if winner == parent:
            break
        parent = winner
    put(ROOT / "offspring.json", dict(rounds=rounds, results=results))


if __name__ == "__main__":
    evolve()
