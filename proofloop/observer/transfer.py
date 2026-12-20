"""Independent graph and time-series tests with full paired feedback and no future lookahead."""
import csv
import io
import json
from hashlib import sha256
from pathlib import Path
from random import Random
import re
from statistics import median
import sys
import tarfile
from urllib.request import urlopen

from .induction import HERE,get,online,advantage,signals,fit,evaluate_gate
from ..summit.external import BASE,make,nx,search,load_judge

SERIES={"sunspots":"SUNACTIVITY","co2":"co2","macrodata":"realgdp"}
TREE="tree15.all.tar.gz"
URLS={name+".csv":f"https://raw.githubusercontent.com/statsmodels/statsmodels/v0.14.4/statsmodels/datasets/{name}/{name}.csv" for name in SERIES}
URLS[TREE]=BASE+TREE


def lock():
    files=list(HERE.glob("*.py"))+[HERE/(f+".json") for f in ("programs","learned","pairs","records")]
    for name in ("summit","autonomy"):
        files.extend((HERE.parent/name).glob("*.py"))
    files.append(HERE.parent/"summit/frozen.json")
    return {str(p.relative_to(HERE.parent)).replace(chr(92),"/"):
        sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest() for p in sorted(files)}


def forecast(data,name):
    rows=list(csv.DictReader(io.StringIO(data.decode("utf-8-sig"))))
    xs=[float(r[SERIES[name]]) for r in rows if r[SERIES[name]].strip().lower() not in ("","nan","na",".")]
    assert len(xs)>150
    for i in range(4,len(xs)):
        a=xs[i-1]
        b=2*a-xs[i-2]
        loss=[abs(t-xs[i]) for t in (a,b,median(xs[i-4:i]))]
        # Normalize for online feedback only. Acceptance uses original units.
        y=round(100*(loss[0]-loss[1])/(loss[0]+loss[1]+1e-12))
        yield y,loss,None


def graphs(data):
    selected=set(Random(131353).sample(range(7741),768))
    spec=json.loads((HERE.parent/"summit/frozen.json").read_bytes())
    judge=load_judge(spec["judge"])
    n=0
    with tarfile.open(fileobj=io.BytesIO(data),mode="r:gz") as tar:
        for member in sorted(tar.getmembers(),key=lambda m:m.name):
            if not member.isfile() or not member.name.endswith(".txt"):
                continue
            if member.size>4000000:
                raise ValueError("oversize")
            for line in tar.extractfile(member):
                n+=1
                if n-1 not in selected:
                    continue
                vals=list(map(int,re.findall(rb"\d+",line)))
                g=nx.Graph()
                g.add_edges_from(zip(vals[::2],vals[1::2]))
                if len(vals)!=28 or not nx.is_tree(g) or set(g)!=set(range(15)):
                    raise ValueError("graph")
                row=make(g,n+50000,"order15")
                outcomes=[search(row,judge,**rule) for rule in [
                    dict(main="legacy"),spec["selected"],dict(main="focus"),dict(main="shuffle")]]
                if any(cost>row["budget"] for sol,cost in outcomes):
                    raise ValueError("budget")
                (a,x),(b,y)=outcomes[:2]
                yield advantage([int(bool(a)),x,int(bool(b)),y,row["budget"]]),[
                    int(sol is None) for sol,_ in outcomes],[c for _,c in outcomes]
    if n!=7741:
        raise ValueError("census count")


def evaluate(items,learned):
    pay=[y for y,l,c in items]
    tr=list(signals(pay,get("programs.json"),learned["features"]))
    chosen=learned["shadow"]
    params=[chosen[k] for k in ("decay","prior")]
    policy=list(online(tr,*params))
    n=len(tr)
    arms={name:[i]*n for i,name in enumerate(["A","B","direct","shuffle"][:len(items[0][1])])}
    arms["candidate"]=[a for a,k in policy]
    arms["no_context"]=[a for a,k in online(tr,*params,context=False)]
    arms["no_forgetting"]=[a for a,k in online(tr,1,params[1])]
    arms["last"]=[1]+[int(v>=0) for v in pay[:-1]]
    # A simple scalar Euclidean online squared-error fit, fixed step size.
    w=0.
    arms["sgd"]=[]
    for y in pay:
        arms["sgd"].append(int(w>=0))
        w+=.2*(y/120-w)
    losses={k:[row[1][a] for a,row in zip(seq,items)] for k,seq in arms.items()}
    totals={k:round(sum(l),6) for k,l in losses.items()}
    primary=totals["candidate"]
    calls={k:sum(row[2][a] for a,row in zip(seq,items)) for k,seq in arms.items()} if items[0][2] else {}
    compare=[b-a for a,b in zip(losses["candidate"],losses["B"])]
    chunks=[round(100000*sum(compare[j*n//6:(j+1)*n//6])) for j in range(6)]
    return dict(n=n,loss=totals,calls=calls,paid_pair=calls.get("A",0)+calls.get("B",0),
                wins=sum(d>0 for d in compare),losses=sum(d<0 for d in compare),
                ablated_decisions=sum(a!=b for a,b in zip(arms["candidate"],arms["no_context"])),
                actions={k:sum(v==k for _,v in policy) for k in ("reuse","revise","forget")},
                gate=evaluate_gate(learned["expr"],chunks),
                beats_controls=all(primary<v for k,v in totals.items() if k!="candidate"),
                decisions=sha256(bytes(arms["candidate"])).hexdigest())


def execute(root,expected=None):
    if lock()!=get("freeze.json") or fit()!=get("learned.json"):
        raise ValueError("experiment drift")
    root.mkdir(parents=True,exist_ok=True)
    hashes={}
    for name,url in URLS.items():
        p=root/name
        if not p.exists():
            with urlopen(url,timeout=60) as r:
                data=r.read(4000001)
            if len(data)>4000000:
                raise ValueError("invalid data")
            with p.open("xb") as f:
                f.write(data)
        hashes[name]=sha256(p.read_bytes()).hexdigest()
        if expected and expected["hashes"][name]!=hashes[name]:
            raise ValueError("changed data")
    learned=get("learned.json")
    batches={name:evaluate(list(forecast((root/(name+".csv")).read_bytes(),name)),learned)
             for name in SERIES}
    batches["order15"]=evaluate(list(graphs((root/TREE).read_bytes())),learned)
    return dict(hashes=hashes,batches=batches,
        promote=learned["shadow"]["accepted"] and all(r["beats_controls"] and r["gate"] for r in batches.values()))


if __name__=="__main__":
    folder=Path(sys.argv[1])
    old=get("blind.json") if (HERE/"blind.json").is_file() else None
    result=execute(folder,old)
    if old is not None and result!=old:
        raise ValueError("replay mismatch")
    print("verified",result["promote"])
    (folder/"blind.json").write_text(json.dumps(result,indent=2)+"\n")
