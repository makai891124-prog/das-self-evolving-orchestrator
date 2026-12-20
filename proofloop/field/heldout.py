"""Second holdout. First batch is development data from this point on."""
import csv
from hashlib import sha256
import io
import json
import re
import sys
from pathlib import Path
from random import Random
from statistics import median
import tarfile
from urllib.request import urlopen

from .repair import DIR,choose,parse,repair,run,truth
from ..observer.transfer import BASE,make,nx,search,load_judge,HERE,lock,get

TREE="tree16.all.tar.gz"
URLS={name+".csv":f"https://raw.githubusercontent.com/statsmodels/statsmodels/v0.14.4/statsmodels/datasets/{name}/{name}.csv" for name in ("nile","elnino")}
URLS[TREE]=BASE+TREE


def read(name):
    return json.loads((DIR/name).read_bytes())


def signature():
    files=sorted(DIR.glob("*.py"))+[DIR/"attempts.json",DIR/"policy.json",HERE/"blind.json"]
    return {p.name:sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest() for p in files}


def tree_rows(data):
    select=set(Random(720832).sample(range(19320),768))
    spec=json.loads((HERE.parent/"summit/frozen.json").read_bytes())
    judge=load_judge(spec["judge"])
    n=0
    with tarfile.open(fileobj=io.BytesIO(data),mode="r:gz") as tar:
        for member in sorted(tar.getmembers(),key=lambda m:m.name):
            if not member.isfile() or not member.name.endswith(".txt"):
                continue
            if member.size>5000000:
                raise ValueError("size")
            for line in tar.extractfile(member):
                n+=1
                if n-1 not in select:
                    continue
                vals=list(map(int,re.findall(rb"\d+",line)))
                g=nx.Graph()
                g.add_edges_from(zip(vals[::2],vals[1::2]))
                if len(vals)!=30 or not nx.is_tree(g) or set(g)!=set(range(16)):
                    raise ValueError("graph")
                row=make(g,n+80000,"order16")
                runs=[search(row,judge,**rule) for rule in [
                    dict(main="legacy"),spec["selected"],dict(main="focus")]]
                if any(c>row["budget"] for _,c in runs):
                    raise ValueError("budget")
                yield [int(z is None) for z,c in runs],[c for z,c in runs]
    if n!=19320:
        raise ValueError("census size")


def series(data,name):
    # One annual observation or twelve monthly observations per elapsed year.
    rows=list(csv.reader(io.StringIO(data.decode("utf-8-sig"))))[1:]
    width=2 if name=="nile" else 13
    if any(len(r)!=width for r in rows):
        raise ValueError("schema")
    xs=[float(v) for r in rows for v in r[1:]]
    for i in range(4,len(xs)):
        yield [round(1000*abs(xs[i]-v)) for v in (xs[i-1],2*xs[i-1]-xs[i-2],median(xs[i-4:i]))],[]


def test(policy,items):
    rows=[r for r,c in items]
    costs=[c for r,c in items]
    matrix=[[100000*r[i]+c[i] for i in range(3)] if c else r for r,c in items]
    progs={k:parse(policy[k],k) for k in ("approve","choose")}
    n=len(items)
    methods={k:[i]*n for i,k in enumerate(("old","incumbent","direct"))}
    for k,span in (("last",1),("rolling",24),("all",n)):
        methods[k]=[min(range(3),key=lambda a:sum(x[a] for x in matrix[max(0,i-span):i])) for i in range(n)]
    methods["generated"]=choose(progs["choose"],matrix)
    scores={k:[r[a] for r,a in zip(rows,actions)] for k,actions in methods.items()}
    totals={k:sum(s) for k,s in scores.items()}
    # Program sees six block totals per method. Prevent long lists in the interpreter.
    m=[[sum(s[j*n//6:(j+1)*n//6]) for j in range(6)] for s in scores.values()]
    promote=run(progs["approve"],m)
    if promote is not truth(m):
        raise ValueError("judge drift")
    calls={k:sum(c[a] for c,a in zip(costs,v)) for k,v in methods.items()} if costs[0] else {}
    return dict(n=n,loss=totals,selected_calls=calls,paid=sum(map(sum,costs)),accept=promote,
                same_as_rolling=methods["rolling"]==methods["generated"],
                actions=[methods["generated"].count(i) for i in range(3)])


def replay(folder):
    if signature()!=read("freeze.json") or lock()!=get("freeze.json"):
        raise ValueError("changed inputs")
    for key,digest in get("blind.json")["hashes"].items():
        if sha256((folder/key).read_bytes()).hexdigest()!=digest:
            raise ValueError("first batch changed")
    policy=repair(folder)
    if policy!=read("policy.json"):
        raise ValueError("policy mismatch")
    old=read("second.json") if (DIR/"second.json").exists() else None
    hashes={}
    for name,url in URLS.items():
        p=folder/name
        if not p.exists():
            with urlopen(url,timeout=60) as r:
                data=r.read(4000001)
            if len(data)>4000000:
                raise ValueError("size")
            with p.open("xb") as f:
                f.write(data)
        hashes[name]=sha256(p.read_bytes()).hexdigest()
        if old and old["hashes"][name]!=hashes[name]:
            raise ValueError("new input mismatch")
    result={key:test(policy,list(series((folder/(key+".csv")).read_bytes(),key))) for key in ("nile","elnino")}
    result["order16"]=test(policy,list(tree_rows((folder/TREE).read_bytes())))
    summary=dict(hashes=hashes,batches=result)
    if old is not None and old!=summary:
        raise ValueError("result mismatch")
    (folder/"second.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("second batch verified")


if __name__=="__main__":
    replay(Path(sys.argv[1]))
