"""Train on the published v11 experiments. Write one frozen artifact before new data."""
from hashlib import sha256
from pathlib import Path
import json
import sys
from .landscape import audit,train,load_judge,rank
from .induce import synthesize,sources,recover
from ..autonomy import transfer as t


def calibration():
    for i,g in enumerate(t.nx.nonisomorphic_trees(13)):
        grid,idx=t.grid(g,711371+i)
        coords=[idx[frozenset(e)] for e in sorted(tuple(sorted(e)) for e in g.edges())]
        yield dict(case=i,edges=sorted(tuple(sorted(e)) for e in g.edges()),
                   initial=[grid[x][y] for x,y in coords],order=[coords.index(p) for p in sorted(coords)],
                   budget=3*len(grid[0]),seed=336713+i,outcome="seen13")


def signature():
    root = Path(__file__).parent
    return {f:sha256((root/f).read_bytes().replace(b"\r\n",b"\n")).hexdigest()
            for f in ("landscape.py","program.py","generations.json","induce.py","freeze.py",
                      "reconstruct.py","challenge.py","evolve.py","external.py")}


def build():
    d = synthesize(sources())
    judge = load_judge(d)
    a = train(d)
    # The previous run's test is development data now. Rank once, before new data.
    cases = list(calibration())
    winner = a["champion"]
    if "threshold" not in winner:
        raise ValueError("no escape event to test")
    policies = [dict(main="legacy"),dict(main="shuffle"),dict(main="focus"),winner]
    policies.extend(dict(winner,decay=decay,bonus=b) for decay,b in
                    ((0,0),(.7,0),(.7,.5),(.95,.5),(1,0)))
    records = []
    for policy in policies:
        score,_ = audit(cases,judge,policy)
        records.append(score)
        print("calibrate",policy,score["hits"],score["calls"],flush=True)
    if [r["hits"] for r in records[:2]] != [1168,1138]:
        raise ValueError("v11 baseline mismatch")
    best = min(records,key=rank)["rule"]
    historical,_ = recover()
    record,ans = audit(historical,judge,best)
    regression = [r["case"] for r,p in zip(historical,ans) if r["second"][0] and not p[0]]
    misses = [r["case"] for r,p in zip(historical,ans) if r["outcome"]=="loss" and not p[0]]
    return dict(judge=d,learning=a,calibration=records,selected=best,history=record,
                lost=regression,unrepaired=misses,replace=not regression and record["hits"]>589,
                sources=signature(),networkx=t.nx.__version__)


if __name__=="__main__":
    output=Path(sys.argv[1])
    if output.exists():
        raise FileExistsError(output)
    contents = json.dumps(build(),sort_keys=True,indent=2).encode()
    output.write_bytes(contents)
    print("frozen",sha256(contents).hexdigest())
