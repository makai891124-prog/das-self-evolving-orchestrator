"""Equal query budgets for sign reversal, wider visibility and accumulated evidence."""
from hashlib import sha256
import importlib.util
import json
from math import cos, exp, pi, sqrt
from pathlib import Path
from random import Random
import sys

import numpy as np
from scipy.optimize import differential_evolution

# Optional, hash-checked sibling implementation in the DAS research portfolio.
ROUTER_SHA = "de9b154f83dc5b44cca728d38f50af7b5813c890188712ea023cb5117ebd9655"


def router_class():
    source = Path(__file__).resolve().parents[3] / "das-unified-ql-agi/das_ql_agi/quantum_core/amplitude_router.py"
    if not source.exists():
        return None
    if sha256(source.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != ROUTER_SHA:
        raise ValueError("unknown router revision")
    spec = importlib.util.spec_from_file_location("portfolio_router", source)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod.ClassicalUCBRouter


LAND = {
    "rastrigin": (5.12, lambda x,y: 20+x*x+y*y-10*(cos(2*pi*x)+cos(2*pi*y))),
    "ackley": (5, lambda x,y: 20+exp(1)-20*exp(-.2*sqrt((x*x+y*y)/2))
               - exp(.5*(cos(2*pi*x)+cos(2*pi*y)))),
    "himmelblau": (5, lambda x,y: (x*x+y-11)**2+(x+y*y-7)**2),
    "rosenbrock": (2, lambda x,y: (1-x)**2+100*(y-x*x)**2),
}


def overview(archive, pool, method):
    # No calls to the objective. Distant unknown points earn an exploration bonus.
    if method == "restart":
        return pool[0]
    x, y = np.array([p for p,v in archive]), np.array([v for p,v in archive])
    dist2 = ((np.asarray(pool)[:,None,:] - x[None,:,:])**2).sum(axis=-1)
    novelty = np.sqrt(dist2.min(axis=1))
    if method == "far":
        return pool[int(np.argmax(novelty))]
    # Softened inverse-square potential, normalized against sampling density.
    mass = np.exp(-(y-y.min())/(np.std(y)+1e-12))
    w = 1/(dist2 + 0.0025)
    gravity = (w @ mass) / w.sum(axis=1)
    score = gravity if method == "gravity" else gravity + .7*novelty
    return pool[int(np.argmax(score))]


def run(name, mode, seed, budget=160, router=None):
    span, f = LAND[name]
    rng = Random(seed)
    draw = lambda: (rng.random(),rng.random())
    archive = []

    def evaluate(p):
        if len(archive) >= budget:
            raise RuntimeError("query budget")
        value = float(f(*((2*u-1)*span for u in p)))
        archive.append((tuple(float(x) for x in p),value))
        return value

    if mode == "scipy":
        if budget % 10:
            raise ValueError("DE budget must be a multiple of ten")
        differential_evolution(evaluate, [(0,1)]*2, maxiter=budget//10-1, popsize=5,
                               tol=0, atol=0, polish=False, seed=seed)
        # Keep all incumbents and spend any queries left by early convergence uniformly.
        while len(archive) < budget:
            evaluate(draw())
    elif mode == "random":
        for _ in range(budget):
            evaluate(draw())
    else:
        agent = router(["restart","far","combined","refine"]) if mode == "ucb" else None
        p = draw()
        v = evaluate(p)
        h = .125
        arm = None
        while len(archive) < budget:
            old = v
            for i in (0,1):
                for sign in (-1,1):
                    if len(archive) == budget:
                        break
                    q = list(p)
                    q[i] = abs(q[i] + sign*h)
                    if q[i] > 1:
                        q[i] = 2-q[i]
                    u = evaluate(q)
                    if (-u > -v if mode == "inverted" else u < v):
                        p,v = tuple(q),u
            if len(archive) == budget:
                break
            if v < old:
                continue
            # New event only after every tested direction fails to improve.
            if h > .002 or mode in ("local","inverted"):
                h *= .5
                continue
            prior = min(b for _,b in archive)
            if agent and arm:
                agent.update(arm, (), float(prior < checkpoint))
            if agent:
                arm, checkpoint = agent.select(), prior
            else:
                arm = mode
            if arm == "refine":
                p,v = min(archive, key=lambda t:t[1])
                h *= .5
                continue
            pool = [draw() for _ in range(48)]
            p = overview(archive,pool,arm)
            v = evaluate(p)
            h = .125
    if len(archive) != budget:
        raise ValueError("budget mismatch")
    return min(v for p,v in archive), archive


def replay():
    router = router_class()
    modes = ["local","inverted","random","restart","far","gravity","combined","scipy"]
    if router:
        modes.append("ucb")
    result = {}
    for name in LAND:
        rows = []
        for i in range(20):
            record = {mode: run(name, mode, 37179+i, router=router) for mode in modes}
            if record["local"][1] != record["inverted"][1]:
                raise AssertionError("sign reversal changed trajectory")
            rows.append({mode: val[0] for mode,val in record.items()})
        result[name] = {"medians": {k:float(np.median([r[k] for r in rows])) for k in modes},
                        "wins_vs_restart": {k:sum(r[k]<r["restart"] for r in rows) for k in modes},
                        "scores": rows}
    return result


if __name__ == "__main__":
    print(json.dumps(replay(),indent=2))
