"""Bounded use of an audited backup. An unchanged failure never authorizes more work."""
from pathlib import Path
from hashlib import sha256
import json

from .landscape import search,load_judge
from .freeze import signature

ROOT = Path(__file__).parent
PIN = "52c974869bdad8dd393ff77ef181b9102c5d733b51e445388cbe15845e93ecd7"


def read_data():
    raw = (ROOT/"frozen.json").read_bytes()
    if sha256(raw.replace(b"\r\n",b"\n")).hexdigest()!=PIN:
        raise ValueError("unrecognized policy")
    frozen = json.loads(raw)
    if frozen["sources"]!=signature():
        raise ValueError("code changed")
    evidence=(ROOT/"results.json").read_bytes().replace(b"\r\n",b"\n")
    if sha256(evidence).hexdigest()!="5556a03d0c799981c3bcc793696ac339e4f9514c4c9209ab4327f72593c6ac96":
        raise ValueError("changed external receipt")
    receipt=json.loads(evidence)
    for key,name in [("certificates_sha256","certs"),("failures_sha256","regressions")]:
        records=json.loads((ROOT/(name+".json")).read_bytes())
        if sha256(json.dumps(records,sort_keys=True).encode()).hexdigest()!=receipt[key]:
            raise ValueError("changed evidence")
    return frozen,receipt


def decide(frozen,results):
    pairs = list(results["results"].values())
    if not pairs or any(len({r["cases"] for r in p.values()})!=1 for p in pairs):
        raise ValueError("unpaired audit")
    for p in pairs:
        for k,r in p.items():
            if (not (0<=r["solved"]<=r["cases"]<=r["calls"]) or
                r["solved"]-p["old"]["solved"]!=r["gained"]-r["lost"]):
                raise ValueError("inconsistent result")
    replace = (frozen["replace"] and all(p["selected"]["lost"]==0 for p in pairs)
               and sum(p["selected"]["gained"] for p in pairs)>0)
    safe = all(p["old_then_new"]["lost"]==0 and
               p["old_then_new"]["solved"]>=p["old_double"]["solved"] for p in pairs)
    total = lambda k,s:sum(p[k][s] for p in pairs)
    useful = (total("old_then_new","solved")>total("old_double","solved")
              and total("old_then_new","calls")<=total("old_double","calls"))
    return "replace" if replace else ("fallback" if safe and useful else "keep")


def attempt(row):
    """Caller supplies the original cap and explicitly opts into the two-stage budget."""
    frozen,results=read_data()
    policy=decide(frozen,results)
    judge=load_judge(frozen["judge"])
    if policy=="replace":
        return search(row,judge,**frozen["selected"])
    z,n=search(row,judge,main="legacy")
    if z is not None or policy!="fallback":
        return z,n
    z,k=search(row,judge,**frozen["selected"])
    return z,n+k


if __name__=="__main__":
    print(decide(*read_data()))
