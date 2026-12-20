"""A phase landscape and exact representation controls. No training or GPU required."""
from math import pi,cos,sin,exp,hypot,sqrt
from random import Random
from statistics import median
import json
from pathlib import Path

# Cayley-Dickson recursion adapted from DAS-Hypercomplex-Matrix-AGI b5f31f6
# Copyright (c) 2026 makai891124-prog (DAS-Hypercomplex-Matrix-AGI Contributors).
# MIT license, see repository LICENSE.
def conj(x):
    return (x[0],)+tuple(-v for v in x[1:])


def mul(x,y):
    if len(x)==1:
        return (x[0]*y[0],)
    n=len(x)//2
    a,b,c,d=x[:n],x[n:],y[:n],y[n:]
    return tuple(u-v for u,v in zip(mul(a,c),mul(conj(d),b)))+tuple(
        u+v for u,v in zip(mul(d,a),mul(b,conj(c))))


def linear(q,x):
    a,b,c,d=q
    rows=((a,-b,-c,-d),(b,a,-d,c),(c,d,a,-b),(d,-c,b,a))
    return tuple(sum(u*v for u,v in zip(r,x)) for r in rows)


def scan(method,seq):
    z=(1.,0.,0.,0.)
    for q in seq:
        z=method(q,z)
    return z


def transport():
    errors=[]
    gaps=[]
    reverse=[]
    for i in range(128):
        rng=Random(241413+i)
        seq=[]
        for j in range(24):
            a=rng.uniform(-1,1)
            seq.append((cos(a),sin(a),0.,0.) if j%2 else (cos(a),0.,sin(a),0.))
        q=scan(mul,seq)
        mat=scan(linear,seq)
        errors.append(hypot(*(u-v for u,v in zip(q,mat))))
        flipped=scan(mul,reversed(seq))
        gaps.append(hypot(*(u-v for u,v in zip(q,flipped))))
        z=scan(mul,seq+[conj(a) for a in reversed(seq)])
        reverse.append(hypot(z[0]-1,*z[1:]))
    assert max(errors)<1e-12 and max(reverse)<1e-12
    return dict(matrix_agrees=True,inverse_agrees=True,
                median_reversal=round(median(gaps),7),same_additive_summary=128)


def run(seed,mode):
    rng=Random(912700+seed)
    phase=rng.uniform(-pi,pi)
    initial=rng.uniform(-pi,pi)
    history=[]
    def evaluate(x):
        t=x-phase
        value=1-cos(7*t)+.25*(1-cos(t))
        history.append((x,value))
        return value
    def champion():
        return min(history,key=lambda h:h[1])[0]
    x=initial
    for round_id in range(24):
        pool=[rng.uniform(-pi,pi) for _ in range(12)]
        if mode=="random":
            for p in pool[:4]:
                evaluate(p)
            continue
        low,high=evaluate(x-.001),evaluate(x+.001)
        step=(high-low)/.002
        if mode=="inverted":
            p=x+.019*((-high)-(-low))/.002
        else:
            p=x-.019*step
        evaluate(p)
        if mode in ("local","inverted"):
            probe=x-.02*step
        elif mode=="restart":
            probe=pool[0]
        else:
            base=min(y for _,y in history)
            def score(p):
                distances=[2-2*cos(p-u) for u,v in history]
                novelty=sqrt(max(0.,min(distances)))
                if mode=="far":
                    return novelty
                weights=[1/(.03+d) for d in distances]
                mass=sum(w*exp(-8*(y-base)) for w,(_,y) in zip(weights,history))/sum(weights)
                return mass+(.7*novelty if mode=="both" else 0)
            probe=max(pool,key=score)
        evaluate(probe)
        x=champion()
    assert len(history)==96
    return min(y for _,y in history)


def benchmark():
    scores={}
    for mode in ("local","inverted","random","restart","far","mass","both"):
        values=[run(i,mode) for i in range(128)]
        scores[mode]=dict(success=sum(v<1e-5 for v in values),median=round(median(values),9),
                          mean=round(sum(values)/len(values),9))
        if mode=="local":
            original=values
        if mode=="inverted":
            assert values==original
    return dict(calls_per_case=96,trials=128,transport=transport(),results=scores)


if __name__=="__main__":
    print(json.dumps(benchmark(),indent=2))
