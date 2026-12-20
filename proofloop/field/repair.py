"""Repair proposals selected on historical outcomes. Model programs never run as native code."""
import ast
from hashlib import sha256
import itertools
from pathlib import Path
from random import Random
import json

from ..observer.transfer import forecast,SERIES
from ..summit.program import parse,run

DIR=Path(__file__).parent
FIXTURES=[([[10,8,9],[9,7,8],[5,8,2]],False),([[2,3],[4,1],[1,1]],True),
          ([[2,1],[2,1],[1,1]],False),([[5,5],[8,9],[0,1]],True),
          ([[1,1],[3,3],[3,3]],False),([[7,7],[4,4],[5,5]],False)]


def truth(x):
    return sum(x[-1])<min(map(sum,x[:-1]))


def gate_check(f):
    for mat,label in FIXTURES:
        if run(f,mat) is not truth(mat):
            return False
    # Exhaust the small cube, varying all three tools and two periods.
    for values in itertools.product(range(3),repeat=6):
        x=[list(values[j:j+2]) for j in range(0,6,2)]
        if run(f,x) is not truth(x):
            return False
    return True


def mutate(src,gate):
    # Lower a sentinel only inside a bounded test. Other unsupported calls still fail.
    # Try all relational substitutions, including the original.
    if not gate:
        src=src.replace("float('inf')","1000000000")
    name="approve" if gate else "choose"
    f=parse(src,name)
    yield ast.unparse(f)
    if gate:
        for x in ast.walk(f):
            if isinstance(x,ast.Compare) and len(x.ops)==1:
                before=x.ops
                for cl in (ast.Lt,ast.LtE,ast.Eq,ast.GtE,ast.Gt,ast.NotEq):
                    x.ops=[cl()]
                    yield ast.unparse(f)
                x.ops=before


def action(f,x):
    if len(x)>24 or any(len(row)!=3 or min(row)<0 or max(row)>10000000 for row in x):
        raise ValueError("unsupported costs")
    a=run(f,x)
    if type(a) is not int or not 0<=a<3:
        raise ValueError("invalid action")
    return a


def choose(f,z):
    return [action(f,z[max(0,i-24):i]) for i in range(len(z))]


def repair(root):
    programs=json.loads((DIR/"attempts.json").read_bytes())
    streams=[[[round(v*1000) for v in losses] for _,losses,_ in
              forecast((root/(key+".csv")).read_bytes(),key)] for key in SERIES]
    rules={}
    verifiers={}
    history=[]
    seen=set()
    raw=set()
    failures=0
    for g in range(13):
        for arm in range(2):
            source=programs[f"{g}_{arm}"]
            raw.add(ast.unparse(parse(source,"approve" if arm else "choose")))
            for s in mutate(source,bool(arm)):
                if s in seen:
                    continue
                seen.add(s)
                try:
                    if arm:
                        if gate_check(parse(s,"approve")):
                            verifiers[s]=g
                        else:
                            failures+=1
                    else:
                        fn=parse(s,"choose")
                        scores=[]
                        for stream in streams:
                            a=choose(fn,stream)
                            best=min(map(sum,zip(*stream)))
                            scores.append(round(sum(row[k] for k,row in zip(a,stream))/best,7))
                        rules[s]=[g,scores]
                except Exception:
                    failures+=1
        history.append([len(seen),failures,len(rules),len(verifiers)])
    pick=min(rules,key=lambda k:(sum(rules[k][1]),k not in raw,len(k),k))
    gate=min(verifiers,key=lambda k:(k not in raw,len(k),k))
    return dict(history=history,labels_wrong=[i for i,(x,y) in enumerate(FIXTURES) if truth(x)!=y],
                choose=pick,approve=gate,direct_choice=pick in raw,direct_gate=gate in raw,
                ratios=rules[pick][1],surviving_gates=len(verifiers),surviving_rules=len(rules))
