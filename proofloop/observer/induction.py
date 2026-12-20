"""Automatic dimension selection, counterexample-guided gate synthesis and causal replay."""
import ast
from collections import Counter
import itertools
import json
from pathlib import Path
from ..summit.program import parse,run

HERE=Path(__file__).parent


def get(file):
    return json.loads((HERE/file).read_bytes())


def advantage(row):
    a,x,b,y,c=row
    return (b-a)*100+int(20*(x-y)/c)


def scalar(fn,x):
    v=run(fn,x)
    if type(v) not in (int,bool):
        raise ValueError("non scalar")
    return int(v)


def collision(rows,columns):
    groups=Counter()
    mixed=pairs=0
    counts=Counter()
    for i,row in enumerate(rows):
        key=(row["group"],*(c[i] for c in columns))
        pairs+=groups[key]
        mixed+=groups[key]-counts[key,row["label"]]
        groups[key]+=1
        counts[key,row["label"]]+=1
    return dict(groups=len(groups),pairs=pairs,conflicting=mixed)


def partition(rows,fns):
    # No outcome enters dimension selection. Unknown sources remain one common sentinel.
    columns={}
    for key,fn in fns.items():
        try:
            columns[key]=[scalar(fn,r["code"]) if r["code"] else None for r in rows]
        except Exception:
            continue
    selected=[]
    history=[collision(rows,[])]
    for _ in range(3):
        score,k=min((collision(rows,[columns[n] for n in selected+[k]])["pairs"],k) for k in columns)
        if score>=history[-1]["pairs"]:
            break
        selected.append(k)
        history.append(collision(rows,[columns[n] for n in selected]))
    return dict(steps=history,features=selected,
                length=collision(rows,[[len(r["code"]) for r in rows]]),
                available=sum(bool(r["code"]) for r in rows),
                exact=collision(rows,[[tuple(r["code"]) for r in rows]]))


CASES=[([2]*6,True),([-2]*6,False),([0]*6,False),([-3]*5+[20],False),
       ([2,-2]*3,False),([5,2,4,-1,2,1],True),([0]*5+[100],False)]


def gates(programs):
    # Mine closed summarisers from model code. Recombine by comparisons also seen in it.
    terms=set()
    ops=set()
    direct={}
    for key,src in programs.items():
        name="accept" if key.endswith("_2") else "feature"
        try:
            fn=parse(src,name)
            for node in ast.walk(fn):
                if isinstance(node,ast.Call) and ast.unparse(node) in (
                        "len(x)","max(x)","min(x)","sum(x)"):
                    terms.add(ast.unparse(node))
                if isinstance(node,ast.Compare):
                    ops.update(type(op) for op in node.ops if isinstance(op,(ast.Gt,ast.Lt,ast.GtE,ast.LtE)))
            if name=="accept":
                direct[key]=sum(run(fn,x) is y for x,y in CASES)
        except Exception:
            continue
    winners=[]
    for a,b,op in itertools.product(sorted(terms),sorted(terms),sorted(ops,key=lambda o:o.__name__)):
        expr=ast.unparse(ast.Compare(ast.parse(a,mode="eval").body,[op()],[ast.parse(b,mode="eval").body]))
        fn=parse("def accept(x): return "+expr,"accept")
        if all(run(fn,x) is y for x,y in CASES):
            winners.append(expr)
    return dict(direct=direct,terms=sorted(terms),winners=winners)


def evaluate_gate(expr,blocks):
    if not expr:
        return False
    return run(parse("def accept(x): return "+expr,"accept"),blocks) is True


def discover(stream,programs):
    examples=[stream[t-12:t] for t in range(12,len(stream))]
    target=stream[12:]
    cols={}
    fns={}
    counts=[]
    rejected=[]
    for gen in range(12):
        for key,source in programs.items():
            if not key.startswith(str(gen)+"_") or key.endswith("_2"):
                continue
            try:
                fn=parse(source,"feature")
                col=[scalar(fn,x) for x in examples]
                fns[key]=fn
                if col not in cols.values() and len(set(col))>=2:
                    cols[key]=col
            except Exception:
                rejected.append(key)
        counts.append(len(cols))
    # Bounded least-squares stump fit. Reward magnitude includes paid oracle costs.
    choices=[]
    total=sum(target)
    for key,col in cols.items():
        order=sorted(zip(col,target))
        left=0
        for i,(x,y) in enumerate(order[:-1],1):
            left+=y
            if i<60 or len(order)-i<60 or x==order[i][0]:
                continue
            gain=left**2/i+(total-left)**2/(len(order)-i)-total**2/len(order)
            choices.append((round(gain,7),key,x))
    # Compare against exact feature aliases. Greedy rank separation alone can select duplicates.
    selected=[]
    states=[]
    for gain,key,t in sorted(choices,reverse=True):
        bits=[v<=t for v in cols[key]]
        if any(sum(a!=b for a,b in zip(old,bits))<len(bits)*.08 or
               sum(a==b for a,b in zip(old,bits))<len(bits)*.08 for old in states):
            continue
        selected.append([key,t,gain])
        states.append(bits)
        if len(states)==3:
            break
    return selected,dict(generations=counts,failed=rejected),fns


def signals(stream,programs,selected):
    tests=[(parse(programs[k],"feature"),t) for k,t,_ in selected]
    for i,y in enumerate(stream):
        if i<12:
            yield 0,y
        else:
            x=stream[i-12:i]
            yield sum((scalar(fn,x)<=t)<<j for j,(fn,t) in enumerate(tests)),y


def online(trace,decay,prior,context=True):
    # Predict before observing either arm. Exponential discount is per contact, not wall time.
    mass={}
    total=0.0
    full=0
    for i,(cell,y) in enumerate(trace):
        local,last=mass.get(cell,(0.0,i))
        local*=decay**max(0,i-1-last)
        forecast=local+prior*total if context else total
        chosen=int(forecast>=0)
        long=int(full>=0)
        action="revise" if chosen!=int(total>=0) else ("forget" if chosen!=long else "reuse")
        yield chosen,action
        mass[cell]=(local+y,i)
        total=decay*total+y
        full+=y


def block_gain(trace,policy,start):
    diffs=[(a-1)*y for (_,y),(a,_) in zip(trace,policy)][start:]
    return [sum(diffs[j*len(diffs)//6:(j+1)*len(diffs)//6]) for j in range(6)]


def fit():
    programs=get("programs.json")
    stream=list(map(advantage,get("pairs.json")))
    selected,stats,fns=discover(stream[:2100],programs)
    gate=gates(programs)
    expr=min(gate["winners"],key=lambda s:(len(s),s),default=None)
    trace=list(signals(stream,programs,selected))
    # Stress test old assumptions by exchanging the two names in alternate
    # development blocks. No external data, no synthetic outcomes.
    flipped=list(signals([v*(-1 if (i//97)%2 else 1) for i,v in enumerate(stream)],programs,selected))
    proposals=[]
    for decay,prior in itertools.product([0,.3,.75,.93,.98,.995,1],[0,.05,.25,1]):
        policy=list(online(trace,decay,prior))
        blocks=block_gain(trace,policy,2100)
        stress=block_gain(flipped,list(online(flipped,decay,prior)),2100)
        proposals.append(dict(decay=decay,prior=prior,blocks=blocks,stress=stress,
            accepted=evaluate_gate(expr,blocks) and evaluate_gate(expr,stress),score=sum(blocks)))
    # Preserve the best nontrivial shadow for external testing even if rejected.
    top=max(proposals,key=lambda p:(p["accepted"],p["score"]+sum(p["stress"])))
    def record(trace,policy):
        return dict(total=sum(y*a for (k,y),(a,_) in zip(trace,policy)),
                    actions=dict(Counter(k for a,k in policy)),
                    recovered=sum(y<=-80 and a==0 for (_,y),(a,_) in zip(trace,policy)),
                    surrendered=sum(y>=80 and a==0 for (_,y),(a,_) in zip(trace,policy)))
    trial=list(online(trace,top["decay"],top["prior"]))
    return dict(features=selected,development=stats,ledger=partition(get("records.json"),fns),
                gate=gate,expr=expr,grid=proposals,shadow=top,history=record(trace,trial),
                train_losses=sum(y<=-80 for y in stream[:2100]),validation_losses=sum(y<=-80 for y in stream[2100:]))
