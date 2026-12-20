"""Use the local model's own size function as an edit. Search one expression class at a time."""
import ast
from collections import Counter
from copy import deepcopy
from itertools import permutations
from pathlib import Path
import json

from .challenge import shapes,challenge
from .program import parse,run
from .reconstruct import recover
from ..autonomy.transfer import nx,check


def sources():
    return json.loads(Path(__file__).with_name("generations.json").read_bytes())


def replace(source,old,new,mask):
    class Transform(ast.NodeTransformer):
        offset = 0
        def visit(self,node):
            if isinstance(node,ast.expr) and ast.dump(node)==old:
                self.offset += 1
                if mask & (1 << (self.offset-1)):
                    return deepcopy(new)
            return super().visit(node)
    return ast.unparse(ast.fix_missing_locations(Transform().visit(deepcopy(source))))


def probes():
    # Retain both disconnected and cyclic shapes. Never consult the larger transfer set.
    for row in shapes(2,4):
        E = row["edges"]
        for L in permutations(range(1,len(E)+1)):
            g = nx.Graph()
            g.add_edges_from(E)
            yield E,list(L),check(g,L)


def synthesize(bank):
    history,_ = recover()
    dev = [r for r in history if r["outcome"]=="loss"]
    tested = list(shapes())
    # Rank the verifier programs using the small traces alone.
    tested_old = [(challenge(v["text"],dev)["prior"],k) for k,v in bank.items() if k.startswith("verify")]
    source = max(tested_old)[1]
    f = parse(bank[source]["text"],"valid")
    bad = challenge(bank[source]["text"],tested)
    if bad.get("passed"):
        raise ValueError("no repair needed")
    # Find an exact dimension predictor on graph metadata, without giving it the test labels.
    sizes = []
    for name,sample in bank.items():
        if not name.startswith(("dim","extent")):
            continue
        try:
            s = parse(sample["text"],"size")
            if len(s.body)!=1 or not isinstance(s.body[0],ast.Return):
                continue
            if all(run(s,r["edges"])==len(nx.Graph(r["edges"])) for r in tested):
                sizes.append((len(ast.dump(s)),name,s.body[0].value))
        except Exception:
            continue
    _,name,hole = min(sizes)
    counts = Counter(ast.dump(node) for node in ast.walk(f) if isinstance(node,ast.expr))
    proposals = []
    # Try global edits first. On failure split equivalent syntax by occurrence.
    edits = [(key,(1<<n)-1) for key,n in counts.items() if n>=2]
    initial = len(edits)
    edits.extend((key,mask) for key,n in counts.items() if 2<=n<=5 for mask in range(1,(1<<n)-1))
    for key,mask in edits:
        try:
            variant = replace(f,key,hole,mask)
            candidate = parse(variant,"valid")
            case = bad["case"]
            if run(candidate,case["E"],case["L"]) is not case["required"]:
                continue
            if not challenge(variant,tested+dev).get("passed"):
                continue
            proposals.append(variant)
        except Exception:
            continue
    winner = min(proposals,key=lambda v:(len(v),v))
    judge = parse(winner,"valid")
    size = 0
    for E,L,y in probes():
        if run(judge,E,L) is not y:
            raise ValueError("independent rejection")
        size += 1
    # Distil a graded objective from numeric comparisons performed by this checker.
    logs = []
    for r in dev:
        for p in (r["initial"],r["first"][0]):
            values = []
            passed = run(judge,r["edges"],p,comparisons=values)
            logs.append((dict(values),passed))
    common = set.intersection(*(set(d) for d,_ in logs))
    candidates = [(len({d[k] for d,_ in logs}),k) for k in common
                  if all((d[k]==0)==v for d,v in logs)]
    levels,line = max(candidates)
    return dict(teacher=source,before=bad,dimension=name,global_edits=initial,substitutions=len(edits),
                survivors=len(proposals),program=winner,checked=size,levels=levels,comparison_line=line)


def score(spec,E,L):
    judge,line = spec
    trace = []
    passed = run(judge,E,L,comparisons=trace)
    v = dict(trace)[line]
    if passed!=(v==0):
        raise ValueError("objective lost alignment")
    return v


if __name__=="__main__":
    print(json.dumps(synthesize(sources()),indent=2))
