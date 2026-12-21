"""Finite query game. All candidate functions run through the bounded v12 interpreter."""
from math import cos,pi
from random import Random
from pathlib import Path
from hashlib import sha256
import json
import numpy as np
from ..summit.program import parse,run

ROOT=Path(__file__).parent
def get(k):
    return json.loads((ROOT/(k+".json")).read_bytes())


def observe(fn,raw):
    # Bind only requested fields. Hidden rows, targets and task names are never in raw.
    args=[a.arg for a in fn.args.args]
    if len(set(args))!=len(args) or not args or any(a not in raw for a in args):
        raise ValueError("undeclared input")
    return run(fn,*(raw[k] for k in args))


def synthetic(seed):
    r=Random(seed+123013)
    if seed%3==0:
        phase=r.uniform(-pi,pi)
        t=np.arange(180)*2*pi/180
        return np.stack((np.cos(t),np.sin(t)),1),1-np.cos(7*(t-phase))+.25*(1-np.cos(t-phase))
    x=np.array([[r.uniform(-5,5),r.uniform(-5,5)] for _ in range(180)])
    a,b=x.T
    if seed%3==1:
        return x,(a*a+b-11)**2+(a+b*b-7)**2
    return x,20+a*a+b*b-10*np.cos(2*pi*a)-10*np.cos(2*pi*b)


def scenario(data,seed,cap,pool,initial=4):
    X,y=data
    lo=X.min(0)
    Z=np.rint(1000*(X-lo)/np.maximum(1e-12,X.max(0)-lo)).astype(int)
    if len(X)<cap+pool or not np.isfinite(X).all() or not np.isfinite(y).all() or y.max()==y.min():
        raise ValueError("invalid corpus")
    rng=Random(139981+seed)
    # Independent of the outcomes, store candidate priorities for common random numbers.
    start=rng.sample(range(len(Z)),initial)
    priorities=[rng.sample(range(len(Z)),cap+pool) for _ in range(cap-initial)]
    return Z,y,start,priorities,pool


def draws(case,model,intervene=None,detail=False):
    Z,y,begin,priorities,n=case
    ids=begin[:]
    seen=set(ids)
    log=[]
    for order in priorities:
        candidates=[j for j in order if j not in seen][:n]
        points=Z[ids]
        val=y[ids]
        # Scale on the paid prefix. Never use extrema of the unrevealed targets.
        loss=np.rint(1000*(val-val.min())/max(1e-12,val.max()-val.min())).astype(int).tolist()
        if intervene is not None:
            old=loss[:]
            loss=run(intervene,loss)
            if type(loss)!=list or sorted(loss)!=sorted(old):
                raise ValueError("invalid intervention")
        dist=np.rint(np.sqrt(np.mean((Z[candidates,None,:]-points[None,:,:])**2,axis=2))).astype(int)
        if model=="random":
            rank=[0]*n
        elif model=="far":
            rank=dist.min(axis=1).tolist()
        elif model=="mass" or model=="both":
            w=1/(.03+(dist/500.)**2)
            score=w@np.exp(-8*np.array(loss)/1000)/w.sum(axis=1)
            if model=="both":
                score+=.7*dist.min(axis=1)/500.
            rank=score.tolist()
        elif model=="local":
            rank=(-dist[:,loss.index(min(loss))]).tolist()
        elif model=="knn":
            from sklearn.neighbors import KNeighborsRegressor
            knn=KNeighborsRegressor(n_neighbors=3,weights="distance",algorithm="kd_tree")
            rank=(-knn.fit(points,loss).predict(Z[candidates])).tolist()
        else:
            rank=[]
            for j,d in zip(candidates,dist.tolist()):
                z=observe(model,dict(d=d,y=loss,h=points.tolist(),q=Z[j].tolist()))
                if type(z) is not int:
                    raise ValueError("score must be integer")
                rank.append(z)
        best=max(range(n),key=rank.__getitem__)
        chosen=candidates[best]
        if detail:
            log.append([int(dist[best].min()),int(dist.min(axis=1).max()),int(dist[best,loss.index(min(loss))]),
                        int(dist[:,loss.index(min(loss))].min()),int(y[chosen]<val.min())])
        ids.append(chosen)
        seen.add(chosen)
    assert len(ids)==len(seen)==len(begin)+len(priorities)
    # Terminal regret uses full labels only on the evaluation side.
    regret=round(100000*(float(y[ids].min())-float(y.min()))/(float(y.max())-float(y.min())))
    return regret,ids,log


def field_test(f):
    # Statement is an unlabeled byte sequence after dropping the declaration header.
    def pair(s,p):
        return observe(f,dict(s=list(s.encode()),p=list(p.encode())))
    words=["grab n (pairUp xs ys)","omitN n (pairUp xs ys)","drop n (pairUp xs ys)"]
    a,b,c=[pair(s,"frozen") for s in words]
    if any(type(v) not in (list,tuple) or len(v)>6 or
           any(type(k) is not int for k in v) for v in (a,b,c)):
        raise ValueError("short numerical observation required")
    return dict(operations=a!=c,original=a!=b,config=a!=pair(words[0],"repair"),
                missing=pair("","frozen")!=a,rename=a==pair(words[0].replace("xs","xx"),"frozen"))


def sanity(f):
    fixtures=[([2,2,2],[3,3,3],True),([1,1],[1,1],False),([1,1,1],[0,0,0],False),
              ([2,5,3,1],[4,6,5,7],True),([0],[0],False)]
    for a,b,expected in fixtures:
        if run(f,a,b) is not expected:
            return False
    for a,b in [([1,2,21,3],[9,13,8,2]),([0,0,0,0,26],[5,5,5,5,5]),([3,5],[5,3])]:
        v=run(f,a,b)
        if type(v) is not bool or (v and run(f,b,a)):
            return False
        if run(f,a[::-1],b[::-1])!=v or run(f,[x*2 for x in a],[x*2 for x in b])!=v:
            return False
    return True


def perturb(f):
    count=0
    for x in [[1,0,0,0],[0,1,2,3,4],[3]*4,[5,4,2,6],[0,1,1,1,3,3]]:
        v=run(f,x)
        if type(v)!=list or sorted(v)!=sorted(x):
            raise ValueError("changed observed values")
        count+=v!=x
    return count


def report(key,src):
    f=parse(src,{"query":"inspect"}.get(key,key))
    if key=="query":
        return field_test(f)
    if key=="prefer":
        return dict(sanity=sanity(f),isolated_gain=run(f,[0,9,9,9],[100,1,1,1]))
    if key=="intervene":
        return dict(changes=perturb(f))
    cases=[scenario(synthetic(i),i,12,6) for i in range(12)]
    vals=[draws(c,f)[0] for c in cases]
    far=[draws(c,"far")[0] for c in cases]
    return dict(total=sum(vals),far=sum(far),wins=sum(a<b for a,b in zip(vals,far)),
                losses=sum(a>b for a,b in zip(vals,far)))
