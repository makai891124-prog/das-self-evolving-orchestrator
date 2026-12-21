"""Locked UCI finite design search. A trial opens only its paid labels, then the scorer unseals the optimum."""
from hashlib import sha256
import io
from pathlib import Path
from urllib.request import urlopen
import sys
from zipfile import ZipFile
from .learn import *

DATA={
    "airfoil":("291/airfoil+self+noise.zip","airfoil_self_noise.dat",1503),
    "yacht":("243/yacht+hydrodynamics.zip","yacht_hydrodynamics.data",308),
    "hardware":("29/computer+hardware.zip","machine.data",209),
    "wine":("186/wine+quality.zip","winequality-red.csv",1599),
}
URL="https://archive.ics.uci.edu/static/public/"
TRIALS=48


def hashes():
    files=list(ROOT.glob("*.py"))+[ROOT/(s+".json") for s in ["learned","programs","receipts"]]
    files.extend([ROOT.parent/"observer/programs.json",ROOT.parent/"summit/program.py"])
    return {p.relative_to(ROOT.parent).as_posix():sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
            for p in files}


def read(name,folder,pin):
    remote,member,n=DATA[name]
    p=folder/(name+".zip")
    if not p.exists():
        with urlopen(URL+remote,timeout=40) as res:
            data=res.read(2000001)
        if len(data)>2000000 or (pin and sha256(data).hexdigest()!=pin):
            raise ValueError("changed download")
        with p.open("xb") as f:
            f.write(data)
    digest=sha256(p.read_bytes()).hexdigest()
    if pin and digest!=pin:
        raise ValueError("changed archive")
    with ZipFile(p) as z:
        part,=[i for i in z.infolist() if i.filename.split("/")[-1]==member and i.file_size<2000000]
        src=io.BytesIO(z.read(part))
    if name=="hardware":
        # Skip manufacturer, model and the published regression prediction.
        m=np.loadtxt(src,delimiter=",",usecols=range(2,9))
    elif name=="wine":
        m=np.loadtxt(src,delimiter=";",skiprows=1)
    else:
        m=np.loadtxt(src)
    if len(m)!=n or not np.isfinite(m).all():
        raise ValueError("schema")
    return (m[:,:-1],m[:,-1]),digest


class UCB:
    # Reproduction of ClassicalUCBRouter (DAS-Unified-QL-AGI, MIT, 1d0dc0f).
    def __init__(self,names):
        self.data={k:[0,0.] for k in names}
        self.t=0

    def select(self):
        from math import log,sqrt
        def score(k):
            n,r=self.data[k]
            return (1e9 if not n else r/n+.7*sqrt(log(self.t+1)/n),k)
        return max(self.data,key=score)

    def update(self,k,r):
        self.data[k][0]+=1
        self.data[k][1]+=r
        self.t+=1


def evaluate(data,spec,progs,router=UCB):
    X,y=data
    models={k:parse(progs[k],"score") for k in spec["fields"]}
    arms=list(MODES)+list(models)+["knn"]
    trees=spec["policies"]
    agent=router(arms)
    records={k:[] for k in arms+list(trees)+["ucb"]}
    actions=[]
    manifest=sha256()
    for seed in range(TRIALS):
        # Both polarities are fixed before fetching. No previous-trial labels reach the tree.
        case=scenario((X,y if seed%2==0 else -y),seed+82111,CAP,N)
        values=context(case,models,spec["orders"])
        decisions={name:select(info["tree"],values) for name,info in trees.items()}
        decisions["ucb"]=agent.select()
        actions.append(decisions["all"])
        # Independent counterfactual executions share initial points and candidate priorities.
        for k in arms:
            v,ids,_=draws(case,models.get(k,k))
            records[k].append(v)
            manifest.update(json.dumps(ids).encode("ascii"))
        for k,decision in decisions.items():
            records[k].append(records[decision][-1])
        agent.update(decisions["ucb"],1-records["ucb"][-1]/100000)
    gate=parse(progs[spec["spec"]["gate"]],"prefer")
    results={}
    for k,loss in records.items():
        a=records["all"]
        results[k]=dict(total=sum(loss),minimize=sum(loss[::2]),maximize=sum(loss[1::2]),exact=loss.count(0),
                        wins=sum(x<r for x,r in zip(a,loss)),losses=sum(x>r for x,r in zip(a,loss)),
                        accepted=run(gate,a,loss))
    return dict(metrics=results,traces=manifest.hexdigest(),trials=TRIALS,paid_per_arm=TRIALS*CAP,
                total_paid=len(arms)*TRIALS*CAP,chosen=dict(Counter(actions)),
                beats_every_control=all(q["total"]>sum(records["all"]) for k,q in results.items() if k!="all"))


def replay(folder):
    if hashes()!=get("lock"):
        raise ValueError("lock changed")
    folder.mkdir(parents=True,exist_ok=True)
    spec=get("learned")
    programs=get("programs")
    if train(programs)!=spec:
        raise ValueError("changed learning result")
    old=get("blind") if (ROOT/"blind.json").exists() else None
    outputs={}
    pins={}
    for key in DATA:
        dataset,pins[key]=read(key,folder,old["pins"][key] if old else None)
        outputs[key]=evaluate(dataset,spec,programs)
        print(key,"verified",flush=True)
    passed=spec["policies"]["all"]["prefer"] and all(
        d["beats_every_control"] and all(r["accepted"] for k,r in d["metrics"].items() if k!="all")
        for d in outputs.values())
    result=dict(pins=pins,batches=outputs,promote=passed)
    if old and result!=old:
        raise ValueError("holdout mismatch")
    (folder/"blind.json").write_text(json.dumps(result,indent=2)+"\n")
    print("promote",passed)


if __name__=="__main__":
    replay(Path(sys.argv[1]))
