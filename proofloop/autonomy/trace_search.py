"""Distil an objective and transition policy from reviewed code, inside a permutation domain."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, chain
import json
from pathlib import Path
from random import Random
import sys

from . import evolve, proposed


def snapshot(grid):
    """Read flat integer lists actually produced by the fixed, reviewed local model function."""
    observed = {}

    def observe(frame, event, arg):
        if event == "return" and frame.f_code is proposed.sum_check.__code__:
            for name, xs in frame.f_locals.items():
                if type(xs) is list and xs and all(type(x) is int for x in xs):
                    observed[name] = xs

    prior = sys.getprofile()
    try:
        sys.setprofile(observe)
        proposed.sum_check(grid, len(grid), len(grid[0]))
    finally:
        sys.setprofile(prior)
    return observed


OPS = {"length": len, "smallest": min, "largest": max, "total": sum,
       "support": lambda xs: len(set(xs)),
       "frequency": lambda xs: max(Counter(xs).values())}


def stats(values):
    return {name: op(values) for name, op in OPS.items()}


def objective(obs, representation):
    names, left, right = representation
    xs = list(chain.from_iterable(obs[k] for k in names))
    return -abs(OPS[left](xs)-OPS[right](xs))


def distil(grids):
    """Try equality of observed statistics, preferring a graded signal to a flat check."""
    table, _ = evolve.combine()
    records = [(snapshot(g), evolve.judge(table, g)) for g in grids]
    if set(y for _,y in records) != {True, False}:
        raise ValueError("both labels required")
    common = sorted(set.intersection(*(set(o) for o,_ in records)))
    options = []
    for size in range(1, len(common)+1):
        for keys in combinations(common, size):
            examples = [(stats(list(chain.from_iterable(o[k] for k in keys))),y) for o,y in records]
            for left,right in combinations(OPS,2):
                scores = [abs(x[left]-x[right]) for x,_ in examples]
                errors = sum((v == 0) != y for v,(_,y) in zip(scores,examples))
                options.append((errors, -len(set(scores)), (keys,left,right)))
    if not options or min(options)[0]:
        raise ValueError("no faithful representation")
    best = min(options)
    return {"candidates":len(options), "faithful":sum(e==0 for e,_,_ in options),
            "levels":-best[1], "expression":best[2]}


def attempt(grid, rep, action, rule, budget, seed):
    """Mutate occupied entries only. Bits 0,1,2 control worse, equal, better transitions."""
    rng = Random(seed)
    current = [row[:] for row in grid]
    support = [(i,j) for i,row in enumerate(current) for j,z in enumerate(row) if z]
    values = [current[i][j] for i,j in support]
    if sorted(values) != list(range(1,1+len(support))) or budget < 1:
        raise ValueError("need a permutation of positive labels and a positive budget")
    score = objective(snapshot(current),rep)
    used = 1
    while score and used < budget:
        if action == "shuffle":
            rng.shuffle(values)
            for (i,j),z in zip(support,values):
                current[i][j] = z
        elif action == "swap":
            (i,j),(x,y) = rng.sample(support,2)
            current[i][j],current[x][y] = current[x][y],current[i][j]
        else:
            raise ValueError("unknown action")
        proposal = objective(snapshot(current),rep)
        used += 1
        if proposal == 0 or action == "shuffle" or rule & (1 << (1+(proposal>score)-(proposal<score))):
            score = proposal
        else:
            current[i][j],current[x][y] = current[x][y],current[i][j]
    return (current if not score else None),used


def old_cases():
    # Reconstruct only the original 800 replacement failures/controls. No atlas cases.
    rng = Random(775112)
    for r,s in [(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(4,7),(5,8)]:
        for _ in range(100):
            values = rng.sample(range(1,r*s+1),r*s)
            yield [values[i*s:(i+1)*s] for i in range(r)]


def learn():
    cases = list(old_cases())
    distilled = distil(cases)
    options = []
    for action,rule in [("swap",i) for i in range(8)] + [("shuffle",0)]:
        hits = cost = 0
        for i,start in enumerate(cases):
            g,used = attempt(start,distilled["expression"],action,rule,3*len(start[0]),13011+i)
            if g is not None:
                if not evolve.reference(g):
                    raise ValueError("bad training witness")
                hits += 1
            cost += used
        options.append({"action":action,"rule":rule,"solved":hits,"calls":cost})
    best = min(options,key=lambda r:(-r["solved"],r["calls"],r["rule"]))
    return {"training":len(cases),"distilled":distilled,"options":options,"chosen":best,
            "source":{p.name:sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
                      for p in map(Path,(__file__,proposed.__file__,evolve.__file__))}}


if __name__ == "__main__":
    print(json.dumps(learn(),indent=2))
