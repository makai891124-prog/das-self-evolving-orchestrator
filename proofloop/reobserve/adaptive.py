"""Fit acquisition cost and a conditional decision rule on the FIRST holdout only."""
import json
from pathlib import Path
import numpy as np
from ..probe.external import DATA,read,evaluate
from ..probe.learn import (get,parse,run,observe,scenario,draws,context,leaf,select,MODES,
                          DecisionTreeRegressor,CAP,N)
HERE=Path(__file__).parent


def load(key):
    return json.loads((HERE/(key+".json")).read_bytes())


def portfolio():
    progs=get("programs")
    spec=get("learned")
    models={k:parse(progs[k],"score") for k in spec["fields"]}
    gate=parse(progs[spec["spec"]["gate"]],"prefer")
    return list(MODES)+list(models)+["knn"],models,spec,gate


def panel(key,data,rounds,start,models,spec,arms):
    """Action outcomes are never read in order to produce the current observation."""
    X,y=data
    rows=[]
    probes=load("evolve")
    sensors=[parse(p,"sense") for p,receipt in probes["sense"] if isinstance(receipt,dict)]
    for i in range(rounds):
        item={}
        for paid in (4,8):
            case=scenario((X,y if i%2==0 else -y),start+i,CAP,N,paid)
            Z,target,idx,_,_=case
            val=target[idx]
            raw={"h":Z[idx].tolist(),"y":np.rint(1000*(val-val.min())/max(1e-12,val.max()-val.min())).astype(int).tolist()}
            orders={k:[paths[paid-4]] for k,paths in spec["orders"].items()}
            fields=context(case,models,orders)
            for j,f in enumerate(sensors):
                fields[f"sensor{j}"]=observe(f,raw)
            losses={k:draws(case,models.get(k,k))[0] for k in arms}
            item[paid]=dict(fields=fields,loss=losses)
        rows.append(item)
    return rows


def retired(names,gate):
    # Use a valid model-designed retirement test only if it obeys basic dominance.
    candidates=load("evolve")["retire"]
    ok=[s for s,r in candidates if isinstance(r,dict) and r.get("contradictions")==0]
    retire=parse(ok[0],"retire") if ok else None
    archive=get("blind")["batches"]
    loss={m:[a["metrics"][m]["total"] for a in archive.values()] for m in names}
    inferior={}
    for name in names:
        for other in names:
            if other==name:
                continue
            flag=(run(retire,loss[name],loss[other]) if retire else run(gate,loss[other],loss[name]))
            if flag:
                inferior[name]=other
                break
    return inferior,("retire" if retire else "reversed_preference")


def fit_policy(rows,names,paid,view,depth):
    def use(key):
        if view=="prior":
            return key.count("/")==1
        if view=="fresh":
            return key.startswith("sensor")
        return True
    fields=sorted(k for k in rows[0][paid]["fields"] if use(k))
    X=[[r[paid]["fields"][k] for k in fields] for r in rows]
    Y=[[r[paid]["loss"][k] for k in names] for r in rows]
    reg=DecisionTreeRegressor(max_depth=depth,min_samples_leaf=10,random_state=141)
    reg.fit(X,Y)
    return leaf(reg.tree_,0,fields,names)


def use_policy(item,method):
    row=item[method["paid"]]
    return select(method["tree"],row["fields"])


def fit(folder):
    names,models,spec,gate=portfolio()
    inferior,origin=retired(names,gate)
    remaining=[name for name in names if name not in inferior]
    if not remaining:
        raise ValueError("cyclic preferences")
    training={}
    for key in DATA:
        data,_=read(key,folder,get("blind")["pins"][key])
        training[key]=panel(key,data,24,82111,models,spec,remaining)
    trials=[]
    for paid in [4,8]:
        for view in ["prior","fresh","joint"]:
            for depth in [1,2,3]:
                losses=[]
                for hold in DATA:
                    dev=[r for k,v in training.items() if k!=hold for r in v]
                    m=dict(paid=paid,tree=fit_policy(dev,remaining,paid,view,depth))
                    losses.append(sum(r[paid]["loss"][use_policy(r,m)] for r in training[hold]))
                trials.append(dict(paid=paid,view=view,depth=depth,total=sum(losses),loss=losses))
    best={}
    for key in ("all","fresh","prior","joint"):
        eligible=[t for t in trials if key=="all" or t["view"]==key]
        winner=min(eligible,key=lambda t:(t["total"],t["depth"],t["paid"]))
        best[key]=dict(winner,tree=fit_policy(sum(training.values(),[]),remaining,
                            winner["paid"],winner["view"],winner["depth"]))
    return dict(retired=inferior,mechanism=origin,names=remaining,trials=trials,best=best,
                paid_queries=len(remaining)*24*len(DATA)*2*CAP)
