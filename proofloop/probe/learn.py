"""Autonomous program admission and paired rollouts. Experiments never execute model code directly."""
import ast
from collections import Counter
import json
import numpy as np
from sklearn.tree import DecisionTreeRegressor
from .arena import ROOT,get,report,observe,synthetic,scenario,draws,parse,run,field_test,sanity,perturb

MODES=("random","far","local","mass","both")
N=8
CAP=18


def instrument(progs):
    # Operators and prefix access must have appeared in candidate programs.
    # Discover a short observation by testing terms on equivalence pairs.
    raw=json.loads((ROOT.parent/"observer/programs.json").read_bytes())
    terms=set()
    prefix=False
    for s in list(raw.values())+list(progs.values()):
        try:
            src=s.split("```")[1].removeprefix("python").strip() if "```" in s else s
            tree=ast.parse(src)
        except Exception:
            continue
        for node in ast.walk(tree):
            if isinstance(node,ast.Slice):
                prefix=True
            if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id in ("len","max","min","sum"):
                terms.add(node.func.id)
    def synth(word):
        # Only same/different relations are supplied, no scalar outputs.
        candidates=[]
        for field in ("s","p"):
            for term in sorted(terms):
                for end in ([0]+list(range(1,13)) if prefix else [0]):
                    source=field if not end else field+"[:"+str(end)+"]"
                    expr=term+"("+source+")"
                    f=parse("def inspect(s,p): return "+expr,"inspect")
                    try:
                        def emit(a,b):
                            return observe(f,dict(s=list(a.encode()),p=list(b.encode())))
                        if type(emit("","")) is not int:
                            continue
                        base=emit("grab n xs","frozen")
                        same=emit("grab n ys","frozen")
                        changed=emit("drop n xs","frozen")
                        mode=emit("grab n xs","repair")
                        if same!=base:
                            continue
                        if word and base!=changed and mode==base and base!=emit("","frozen"):
                            candidates.append(expr)
                        if not word and base==changed and mode!=base:
                            candidates.append(expr)
                    except Exception:
                        continue
        return min(candidates,key=lambda s:(len(s),s))
    return dict(operators=sorted(terms),prefix=prefix,identity=synth(True),configuration=synth(False))


def pick(programs):
    attempts={}
    score={}
    gates={}
    interventions={}
    for key,src in programs.items():
        kind=key.split(".")[0]
        try:
            if kind=="indices":
                f=parse(src,"indices")
                r=sum(sorted(run(f,t))==list(range(t)) and run(f,t)!=list(range(t)) for t in range(4,26))
                if r==22:
                    interventions[key]=r
            else:
                r=report(kind,src)
            if kind=="intervene" and r["changes"]>=3:
                interventions[key]=r["changes"]
            if kind=="prefer" and r["sanity"] and not r["isolated_gain"]:
                gates[key]=len(src)
            if kind=="score":
                score[key]=r["total"]
            attempts[key]=r
        except Exception as err:
            attempts[key]=type(err).__name__
    return dict(reports=attempts,scores=score,gate=min(gates,key=lambda k:(gates[k],k),default=None),
                experiments=sorted(interventions),observer=instrument(programs))


def probes(programs,spec):
    # Deduplicate by rankings on generated traces, not by program strings.
    cases=[scenario(synthetic(i),i,9,N) for i in range(6)]
    kept={}
    for key in sorted(spec["scores"],key=lambda k:(spec["scores"][k],k)):
        f=parse(programs[key],"score")
        try:
            digest=tuple(tuple(draws(c,f)[1]) for c in cases)
            kept.setdefault(digest,key)
        except Exception:
            continue
    return list(kept.values())[:5]


def permute(progs,keys):
    permutations={}
    for key in keys:
        fn=parse(progs[key],key.split(".")[0])
        try:
            def transform(x):
                return run(fn,x) if fn.name=="intervene" else [x[i] for i in run(fn,len(x))]
            sig=[]
            for i in range(4,CAP+1):
                x=list(range(i))
                v=transform(x)
                if sorted(v)!=x:
                    raise ValueError("invalid permutation")
                sig.append(tuple(v))
            if any(list(p)!=list(range(len(p))) for p in sig):
                permutations.setdefault(tuple(sig),key)
        except Exception:
            pass
    return {k:[list(p) for p in s] for s,k in list(permutations.items())[:3]}


def context(case,fns,orders):
    Z,y,ids,priority,n=case
    p=Z[ids]
    subset=[j for j in priority[0] if j not in ids][:n]
    distortion=np.rint(np.sqrt(np.mean((Z[subset,None,:]-p[None,:,:])**2,axis=2))).astype(int).tolist()
    a=y[ids]
    loss=np.rint(1000*(a-a.min())/max(1e-12,a.max()-a.min())).astype(int).tolist()
    def rank(f,v):
        return np.array([observe(f,dict(d=d,y=v,h=p.tolist(),q=Z[j].tolist())) for j,d in zip(subset,distortion)])
    columns={}
    for k,fn in fns.items():
        base=rank(fn,loss)
        # Treat the score distribution as observations. No absolute candidate identifiers.
        columns[k+"/min"]=int(min(base))
        columns[k+"/max"]=int(max(base))
        columns[k+"/range"]=int(max(base)-min(base))
        for name,seq in orders.items():
            alt=rank(fn,[loss[t] for t in seq[0]])
            columns[k+"/"+name+"/change"]=int(max(abs(base-alt)))
            columns[k+"/"+name+"/choice"]=int(alt.argmax()!=base.argmax())
    return columns


def leaf(tree,i,fields,names):
    if tree.children_left[i]==tree.children_right[i]:
        return dict(action=names[int(np.argmin(tree.value[i].ravel()))],support=int(tree.n_node_samples[i]))
    return dict(field=fields[tree.feature[i]],threshold=float(tree.threshold[i]),
                left=leaf(tree,tree.children_left[i],fields,names),right=leaf(tree,tree.children_right[i],fields,names))


def select(tree,values):
    while "action" not in tree:
        tree=tree["left" if np.float32(values[tree["field"]])<=tree["threshold"] else "right"]
    return tree["action"]


def train(programs):
    spec=pick(programs)
    keys=probes(programs,spec)
    if not keys or not spec["experiments"] or spec["gate"] is None:
        raise ValueError("incomplete portfolio")
    fns={key:parse(programs[key],"score") for key in keys}
    orders=permute(programs,spec["experiments"])
    contexts=[]
    outcomes=[]
    names=list(MODES)+keys
    for i in range(120,300):
        case=scenario(synthetic(i),i,CAP,N)
        contexts.append(context(case,fns,orders))
        outcomes.append([draws(case,fns.get(k,k))[0] for k in names])
    policies={}
    labels=np.array(outcomes)
    prior=int(np.argmin(labels[:120].sum(0)))
    reference=labels[120:,prior].tolist()
    gate=parse(programs[spec["gate"]],"prefer")
    for arm in ("all","no_intervention","intervention_only"):
        fields=[k for k in contexts[0] if arm=="all" or
                ((k.count("/")==1)==(arm=="no_intervention"))]
        if not fields:
            continue
        X=np.array([[x[k] for k in fields] for x in contexts])
        options=[]
        for depth in [1,2,3,4]:
            reg=DecisionTreeRegressor(max_depth=depth,min_samples_leaf=9,random_state=17)
            reg.fit(X[:120],labels[:120])
            tree=leaf(reg.tree_,0,fields,names)
            decisions=[select(tree,c) for c in contexts[120:]]
            y=[row[names.index(a)] for a,row in zip(decisions,outcomes[120:])]
            options.append(dict(depth=depth,tree=tree,loss=sum(y),prefer=run(gate,y,reference),
                                actions=dict(Counter(decisions))))
        policies[arm]=min(options,key=lambda d:(not d["prefer"],d["loss"],d["depth"]))
    return dict(spec=spec,fields=keys,orders=orders,policies=policies,best_development=names[prior],
                validation={k:sum(int(x) for x in labels[120:,i]) for i,k in enumerate(names)},
                cost=180*len(names)*CAP)
