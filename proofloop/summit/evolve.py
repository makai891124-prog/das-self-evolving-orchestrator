"""Return operational counterexamples to the local coder. Decisions use development cases only."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
from itertools import product
import json

from .program import parse, run
from .reconstruct import recover, trace
from ..autonomy.transfer import nx, check

NAMES = {"verify":"valid","move":"move","measure":"energy","trigger":"restart"}


def corrupt(L):
    yield L
    yield L[:-1]
    yield L+[1]
    if len(L)>1:
        yield L[1:]+[L[1]]
    yield [x+1 for x in L]
    yield [-x for x in L]
    yield L[::-1]


def samples(history):
    seen = set()
    for r in sorted(history,key=lambda x:x["outcome"]!="loss"):
        E = r["edges"]
        g = nx.Graph(E)
        for z in (r["initial"],r["first"][0],r["second"][0]):
            if z:
                for L in corrupt(z):
                    tag = (r["case"],tuple(L))
                    if tag in seen:
                        continue
                    seen.add(tag)
                    yield E,L,check(g,L)


def evaluate(kind,source,history):
    example = {}
    try:
        fn = parse(source,NAMES[kind])
        if kind == "verify":
            seen = 0
            for E,L,y in samples(history):
                example = dict(E=E,L=L,required=y)
                v = run(fn,E,L)
                if type(v) is not bool or v!=y:
                    return dict(status="wrong",counterexample=example,got=str(v)[:60],prior=seen)
                seen += 1
            return dict(status="valid_on_sample",tested=seen)
        values = []
        for r in history:
            E,L = r["edges"],r["initial"]
            example = dict(E=E,L=L)
            if kind=="move":
                group = set()
                for t in range(r["budget"]):
                    example["t"] = t
                    p = run(fn,E,L,t)
                    if type(p)!=list or any(type(x)!=int for x in p) or sorted(p)!=sorted(L):
                        return dict(status="invalid permutation",counterexample=example)
                    group.add(tuple(p))
                if len(group)==1:
                    return dict(status="no diversity",counterexample=example)
                values.append(len(group))
            elif kind=="measure":
                for p in (L,r["first"][0],r["second"][0]):
                    if p:
                        v = run(fn,E,p)
                        if type(v)!=int:
                            raise ValueError("expected integer")
                        values.append(v)
            else:
                for t in range(4):
                    v = run(fn,E,L,t)
                    if type(v)!=bool:
                        raise ValueError("expected bool")
                    values.append(v)
        return dict(status="observed",levels=len(set(values)),minimum=min(values),maximum=max(values))
    except Exception as e:
        return dict(status="error",error=type(e).__name__+" "+str(e)[:65],counterexample=example)


def feedback(folder,request,rounds=3):
    rows,_ = recover()
    dev = [r for r in rows if r["outcome"]=="loss"]
    dev += [next(r for r in rows if r["outcome"]==k) for k in ("gain","both_pass","both_fail")]
    report = {}
    for generation in range(rounds):
        for kind in NAMES:
            for j in range(2):
                tag = kind+str(j+2*generation)
                if generation:
                    parent = kind+str(j+2*(generation-1))
                    prev = report[parent]
                    if prev["status"]=="keep":
                        report[tag]=prev
                        continue
                    item = json.loads((folder/(parent+".json")).read_bytes())
                    initial = json.loads((folder/(kind+str(j)+".json")).read_bytes())["request"]
                    if (prev["status"]=="valid_on_sample" or
                        (prev["status"]=="observed" and kind=="measure" and prev["levels"]>1)):
                        report[tag]=dict(status="keep",source=parent)
                        continue
                    msg = initial["prompt"]+"\nPrevious program:\n"+item["text"][:1120]
                    msg += "\nActual diagnostic: "+json.dumps(prev)[:520]
                    msg += "\nRepair all causes, including constraints missed in earlier tests. If there is no error, invent a different method, sensitive to the actual state of the input. Plain integers only. Keep it short."
                    request(folder/(tag+".json"),initial["system"],msg,719311+generation*111+j,680,.28+.25*j)
                if not (folder/(tag+".json")).exists():
                    raise FileNotFoundError(tag)
                source = json.loads((folder/(tag+".json")).read_bytes())["text"]
                report[tag]=evaluate(kind,source,dev)
                print(tag,report[tag]["status"],report[tag].get("error",""),flush=True)
        (folder/f"feedback{generation}.json").write_text(json.dumps(report,indent=2),encoding="utf8")
    return report
