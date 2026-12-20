"""Read McKay's public order-14 tree census and connected order-8 graph file after freezing."""
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import sys
import tarfile
from .landscape import search,load_judge,view,check,nx

BASE = "https://users.cecs.anu.edu.au/~bdm/data/"
FILES = ("tree14.all.tar.gz","graph8c.g6")


def datasets(root):
    count = 0
    with tarfile.open(root/FILES[0],"r:gz") as stream:
        for item in sorted(stream.getmembers(),key=lambda m:m.name):
            if not item.isfile() or not item.name.endswith(".txt"):
                continue
            if item.size>3_000_000:
                raise ValueError("unexpected file")
            for j,line in enumerate(stream.extractfile(item)):
                import re
                nums = list(map(int,re.findall(rb"\d+",line)))
                if len(nums)!=26:
                    raise ValueError(("unrecognized edge list",line[:90]))
                g = nx.Graph()
                g.add_edges_from(zip(nums[::2],nums[1::2]))
                if set(g)!=set(range(14)) or not nx.is_tree(g):
                    raise ValueError("not an order-14 tree")
                count += 1
                yield "trees14",item.name+"/"+str(j),g
    if count!=3159:
        raise ValueError(("tree count",count))
    lines = (root/FILES[1]).read_bytes().splitlines()
    if len(lines)!=11117:
        raise ValueError("graph count")
    for i in sorted(Random(951821).sample(range(len(lines)),512)):
        g = nx.from_graph6_bytes(lines[i])
        if len(g)!=8 or not nx.is_connected(g):
            raise ValueError("invalid graph")
        yield "connected8",str(i),g


def make(g,i,name):
    E = sorted(tuple(sorted(e)) for e in g.edges())
    labels = Random(371923+i).sample(range(1,len(E)+1),len(E))
    if nx.is_bipartite(g):
        side = max(map(len,nx.bipartite.sets(g)))
    else:
        side = (len(g)+1)//2
    return dict(case=i,edges=E,initial=labels,order=list(range(len(E))),
                budget=3*side,seed=729533+i,outcome=name)


def verify(experiment,root):
    if experiment["networkx"]!=nx.__version__:
        raise ValueError("wrong dataset reader")
    judge=load_judge(experiment["judge"])
    rules = {"old":dict(main="legacy"),"shuffle":dict(main="shuffle"),"focus":dict(main="focus"),
             "exit":experiment["learning"]["champion"],
             "memory":experiment["calibration"][6]["rule"],"selected":experiment["selected"]}
    stats,certs,losses = {},{},{}
    for i,(name,ident,g) in enumerate(datasets(root)):
        row=make(g,i,name)
        result={}
        if i%250==0:
            print("processed",i,flush=True)
        seen = {}
        for k,r in rules.items():
            h = str(sorted(r.items()))
            if h not in seen:
                seen[h] = search(row,judge,**r)
            result[k]=seen[h]
        a,b=result["old"],result["selected"]
        result["old_then_new"] = a if a[0] else (b[0],a[1]+b[1])
        result["old_double"] = search(dict(row,budget=2*row["budget"]),judge,main="legacy")
        # Independent controls on invalid inputs and imperfect starts.
        from .program import run
        start = row["initial"]
        for x in (start,start[:-1],start[1:]+[start[1]],[z+1 for z in start]):
            if run(judge[0],row["edges"],x) is not check(g,x):
                raise ValueError(("checker disagreement",ident))
        for key,(sol,cost) in result.items():
            m=stats.setdefault(name,{}).setdefault(key,dict(cases=0,solved=0,calls=0,gained=0,lost=0))
            if cost>row["budget"]*(2 if key in ("old_then_new","old_double") else 1):
                raise ValueError("budget")
            m["cases"]+=1
            m["solved"]+=int(sol is not None)
            m["calls"]+=cost
            m["gained"]+=int(not a[0] and bool(sol))
            m["lost"]+=int(bool(a[0]) and not sol)
        if b[0]:
            certs[name+"/"+ident]=b[0]
        elif a[0]:
            losses[name+"/"+ident]=dict(input=start,witness=a[0])
    digest=lambda obj:sha256(json.dumps(obj,sort_keys=True).encode()).hexdigest()
    return dict(files={f:sha256((root/f).read_bytes()).hexdigest() for f in FILES},
                results=stats,solutions=len(certs),certificates_sha256=digest(certs),
                regressions=len(losses),failures_sha256=digest(losses)),certs,losses


if __name__=="__main__":
    from .freeze import signature
    spec=json.loads(Path(sys.argv[1]).read_bytes())
    if signature()!=spec["sources"]:
        raise ValueError("changed experiment")
    dest=Path(sys.argv[2])
    result,certs,losses=verify(spec,dest)
    for name,content in [("results",result),("certs",certs),("regressions",losses)]:
        with (dest/(name+".json")).open("x",encoding="utf8") as f:
            json.dump(content,f,sort_keys=True)
    print(json.dumps(result))
