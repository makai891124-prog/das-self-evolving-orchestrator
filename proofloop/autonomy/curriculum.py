"""Break policy ties with a larger training input before opening a different source."""
from pathlib import Path
from random import Random
from hashlib import sha256
import json

from . import trace_search as ts


def key(p):
    return -p["solved"],p["calls"],p["rule"]


def promote(initial):
    previous = initial["options"]
    objective = initial["distilled"]["expression"]
    log = []
    shapes = sorted({(len(g),len(g[0])) for g in ts.old_cases()})
    for factor in (2,4,8):
        if sum(p["solved"]==max(t["solved"] for t in previous) for p in previous) == 1:
            break
        rng = Random(61907+factor)
        grids = []
        for r,s in shapes:
            for _ in range(24):
                labels = rng.sample(range(1,r*s*factor+1),r*s*factor)
                grids.append([labels[i*s*factor:(i+1)*s*factor] for i in range(r)])
        choices = []
        for method in previous:
            hits = cost = 0
            for i,start in enumerate(grids):
                g,used = ts.attempt(start,objective,method["action"],method["rule"],
                                    3*len(start[0]),75471+i)
                if g is not None:
                    if not ts.evolve.reference(g):
                        raise ValueError("invalid enlarged witness")
                    hits += 1
                cost += used
            choices.append(dict(method,solved=hits,calls=cost))
        previous = choices
        log.append(dict(factor=factor,cases=len(grids),options=choices))
    return {"from":initial["chosen"],"expression":objective,"events":log,"chosen":min(previous,key=key),
            "parent":sha256(json.dumps(initial,sort_keys=True).encode()).hexdigest(),
            "code":sha256(Path(__file__).read_bytes().replace(b"\r\n",b"\n")).hexdigest()}


if __name__ == "__main__":
    print(json.dumps(promote(ts.learn()),indent=2))
