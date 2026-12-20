"""Reconstruct the entire development stream and re-randomize the 34 losses."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from urllib.request import urlopen
from .observer.induction import HERE,get
from .summit.external import FILES,BASE,datasets,make,load_judge,search


def audit(folder):
    d=HERE.parent/"summit"
    spec=json.loads((d/"frozen.json").read_bytes())
    original=json.loads((d/"results.json").read_bytes())
    failures=json.loads((d/"regressions.json").read_bytes())
    tree=FILES[0]
    target=folder/tree
    if not target.exists():
        with urlopen(BASE+tree,timeout=60) as r:
            data=r.read(300000)
        if sha256(data).hexdigest()!=original["files"][tree]:
            raise ValueError("wrong census")
        with target.open("xb") as f:
            f.write(data)
    if sha256(target.read_bytes()).hexdigest()!=original["files"][tree]:
        raise ValueError("development drift")
    judge=load_judge(spec["judge"])
    results={}
    controls=[dict(main="legacy"),spec["selected"],dict(main="focus")]
    stream=[]
    for i,(name,key,g) in enumerate(datasets(folder)):
        r=make(g,i,name)
        (a,x),(b,y)=[search(r,judge,**p) for p in controls[:2]]
        stream.append([int(bool(a)),x,int(bool(b)),y,r["budget"]])
        if a and not b:
            if failures[name+"/"+key]!=dict(input=r["initial"],witness=a):
                raise ValueError("unexpected loss")
            hits=[0,0,0]
            costs=[0,0,0]
            paired=[0,0,0,0]
            for j in range(32):
                row=dict(r,seed=8645000+i*32+j)
                found=[]
                for m,p in enumerate(controls):
                    sol,n=search(row,judge,**p)
                    hits[m]+=int(bool(sol))
                    costs[m]+=n
                    found.append(int(bool(sol)))
                paired[2*found[0]+found[1]]+=1
            results[str(i)]=dict(hits=hits,costs=costs,joint=paired)
        if i==3158:
            break
    if stream!=get("pairs.json") or len(results)!=34:
        raise ValueError("development outcomes changed")
    return dict(by_case=results,
        hits=[sum(r["hits"][k] for r in results.values()) for k in range(3)],
        costs=[sum(r["costs"][k] for r in results.values()) for k in range(3)],
        joint=[sum(r["joint"][k] for r in results.values()) for k in range(4)],
        old_better=sum(r["hits"][0]>r["hits"][1] for r in results.values()),
        new_better=sum(r["hits"][0]<r["hits"][1] for r in results.values()))


if __name__=="__main__":
    folder=Path(sys.argv[1])
    report=audit(folder)
    if (HERE/"seeds.json").is_file() and get("seeds.json")!=report:
        raise ValueError("different paired result")
    print({k:v for k,v in report.items() if k!="by_case"})
    (folder/"seeds.json").write_text(json.dumps(report,indent=2)+"\n")
