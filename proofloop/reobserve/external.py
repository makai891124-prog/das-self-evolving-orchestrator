"""Second batch. No training call can access these spreadsheets."""
import io
import sys
from hashlib import sha256
from urllib.request import urlopen
from zipfile import ZipFile
from .adaptive import *
from ..probe.external import URL,TRIALS,UCB,hashes

DATA2={
    "power":("294/combined+cycle+power+plant.zip","Folds5x2_pp.xlsx",9568,0,5),
    "energy":("242/energy+efficiency.zip","ENB2012_data.xlsx",768,0,9),
    "concrete":("165/concrete+compressive+strength.zip","Concrete_Data.xls",1030,0,9),
    "estate":("477/real+estate+valuation+data+set.zip","Real estate valuation data set.xlsx",414,1,8),
}


def signature():
    files=list(HERE.glob("*.py"))+[HERE/"evolve.json",HERE/"selection.json",HERE.parent/"probe/blind.json"]
    return {p.name:sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest() for p in files}


def sheet(key,folder,pin):
    url,file,size,skip,stop=DATA2[key]
    p=folder/(key+".zip")
    if not p.exists():
        with urlopen(URL+url,timeout=80) as r:
            data=r.read(9000001)
        if len(data)>9000000 or (pin and sha256(data).hexdigest()!=pin):
            raise ValueError("payload mismatch")
        with p.open("xb") as f:
            f.write(data)
    digest=sha256(p.read_bytes()).hexdigest()
    if pin and digest!=pin:
        raise ValueError("data changed")
    with ZipFile(p) as z:
        part,=[i for i in z.infolist() if i.filename.split("/")[-1]==file and i.file_size<8000000]
        data=z.read(part)
    if file.endswith(".xls"):
        import xlrd
        page=xlrd.open_workbook(file_contents=data).sheet_by_index(0)
        lines=[page.row_values(i) for i in range(1,page.nrows)]
    else:
        import openpyxl
        book=openpyxl.load_workbook(io.BytesIO(data),data_only=True,read_only=True,keep_links=False)
        lines=list(book.worksheets[0].iter_rows(min_row=2,values_only=True))
        book.close()
    rows=np.array([r[skip:stop] for r in lines if r[skip] not in (None,"")],dtype=float)
    if rows.shape!=(size,stop-skip) or not np.isfinite(rows).all():
        raise ValueError("unexpected data shape")
    return (rows[:,:-1],rows[:,-1]),digest


def audit(data,policy,key):
    names,models,spec,gate=portfolio()
    rows=panel(key,data,TRIALS,920141,models,spec,names)
    methods=policy["best"]
    stats={k:[] for k in names+list(methods)+["ucb","previous","full_history"]}
    route=[]
    past={k:0 for k in names}
    agent=UCB(names)
    for item in rows:
        choices={k:use_policy(item,m) for k,m in methods.items()}
        choices["ucb"]=agent.select()
        choices["previous"]=select(spec["policies"]["all"]["tree"],item[4]["fields"])
        choices["full_history"]=min(past,key=past.get)
        route.append(choices["all"])
        for k in names:
            loss=item[4]["loss"][k]
            stats[k].append(loss)
            past[k]+=loss
        for k,v in choices.items():
            budget=methods[k]["paid"] if k in methods else 4
            stats[k].append(item[budget]["loss"][v])
        agent.update(choices["ucb"],1-stats["ucb"][-1]/100000)
    a=stats["all"]
    metrics={k:dict(total=sum(v),minimize=sum(v[::2]),maximize=sum(v[1::2]),exact=v.count(0),
                 wins=sum(x<y for x,y in zip(a,v)),losses=sum(x>y for x,y in zip(a,v)),
                 accepted=run(gate,a,v)) for k,v in stats.items()}
    return dict(metrics=metrics,actions={k:route.count(k) for k in set(route)},
                regret=a,paid=TRIALS*2*CAP*len(names),per_trial=CAP,
                beats_controls=all(sum(a)<sum(stats[k]) for k in names+["ucb","previous","full_history"]))


def replay(folder):
    if signature()!=load("lock") or hashes()!=get("lock"):
        raise ValueError("changed lock")
    policy=fit(folder)
    if policy!=load("selection"):
        raise ValueError("policy drift")
    old=load("blind") if (HERE/"blind.json").exists() else None
    groups={}
    pins={}
    for key in DATA2:
        data,pins[key]=sheet(key,folder,old["pins"][key] if old else None)
        groups[key]=audit(data,policy,key)
        print("second",key,"verified",flush=True)
    result=dict(pins=pins,batches=groups,promote=all(r["beats_controls"] and
              r["metrics"]["knn"]["accepted"] and r["metrics"]["previous"]["accepted"] for r in groups.values()))
    if old and result!=old:
        raise ValueError("changed holdout scores")
    (folder/"second.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("second promote",result["promote"])


if __name__=="__main__":
    replay(Path(sys.argv[1]))
