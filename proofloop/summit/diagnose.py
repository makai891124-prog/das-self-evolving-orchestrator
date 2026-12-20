"""Historical controls and evidence of stagnation. Do not use final outcomes as input features."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

from .reconstruct import recover,trace
from .landscape import load_judge,search


def diagnose(spec):
    judge = load_judge(spec["judge"])
    rows,counts = recover()
    report = {}
    changes = []
    for row in rows:
        states = trace(row)
        energy = [len(set(w)) for a,b,accept,w in states]
        kind = row["outcome"]
        stats = report.setdefault(kind,Counter())
        stats["after_start"] += len(states)
        stats["repeated"] += len(states)-len({tuple(w) for _,_,_,w in states})
        stats["reverted"] += sum(not accept for _,_,accept,_ in states)
        stats["initially_flat"] += int(len(states)>=2 and max(energy)==energy[0])
        log = []
        z,cost = search(row,judge,**spec["selected"],log=log)
        stats["accepted"] += int(bool(z))
        stats["calls"] += cost
        if kind=="loss" or bool(z)!=bool(row["second"][0]):
            changes.append(dict(case=row["case"],before=kind,now=bool(z),calls=cost,
                                switches=sum(e[0]!=spec["selected"]["main"] for e in log)))
    return dict(counts=counts,controls=report,changes=changes,
                source_sha256=sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest())


if __name__=="__main__":
    print(json.dumps(diagnose(json.loads(Path(__file__).with_name("frozen.json").read_bytes())),
                     sort_keys=True,indent=2))
