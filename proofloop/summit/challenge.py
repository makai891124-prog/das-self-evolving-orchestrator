"""Cross new support boundaries whenever a verifier fits the development traces."""
from itertools import permutations
import json

from .program import parse, run
from .evolve import samples
from ..autonomy.transfer import nx,check


def shapes(start=2,stop=5):
    for g in nx.graph_atlas_g():
        if start<=len(g)<=stop and not list(nx.isolates(g)):
            edges = sorted(tuple(sorted(p)) for p in g.edges())
            labels = list(range(1,len(edges)+1))
            yield {"case":str(g.graph["name"]),"edges":edges,"initial":labels,
                   "first":[labels[1:]+labels[:]],"second":[labels[::-1]],"outcome":"probe"}


def challenge(source,rows):
    total = 0
    case = {}
    try:
        fn = parse(source,"valid")
        for E,L,truth in samples(rows):
            case = dict(E=E,L=L,required=truth)
            x = run(fn,E,L)
            if type(x)!=bool or x!=truth:
                return dict(prior=total,case=case,actual=str(x)[:50])
            total += 1
    except Exception as e:
        return dict(prior=total,case=case,error=type(e).__name__+" "+str(e)[:64])
    return dict(prior=total,passed=True)


def revise(folder,request):
    log = json.loads((folder/"feedback2.json").read_bytes())
    base = max((k for k in log if log[k]["status"]=="valid_on_sample"),key=lambda k:log[k]["tested"])
    old = json.loads((folder/(base+".json")).read_bytes())
    bank = list(shapes())
    from .reconstruct import recover
    bank += [r for r in recover()[0] if r["outcome"]=="loss"]
    reports = []
    choice = old["text"]
    for i in range(5):
        result = challenge(choice,bank)
        reports.append(dict(name=base if i==0 else f"atlas{i}",result=result))
        print(reports[-1],flush=True)
        if result.get("passed") or i==4:
            break
        msg = old["request"]["prompt"].split("Historical")[0]
        msg += "Your previous def valid(E,L) is wrong outside some graphs. All vertices occur, edges and vertices can have different counts. Choose your own data representation. No imports.\n"+choice[:1050]
        msg += "\nFirst failing test: "+json.dumps(result)+"\nRebuild the checker. Only return def valid(E,L): with its code."
        choice = request(folder/f"atlas{i+1}.json",old["request"]["system"],msg,321017+i,570,.22+.11*i)
    (folder/"atlas.json").write_text(json.dumps(reports,indent=2),encoding="utf8")
