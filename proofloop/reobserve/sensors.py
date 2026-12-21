"""Counterexample refinement of the statement instrument, without receipt IDs as features."""
from ..probe.learn import get,parse,observe


def acquire(rows):
    # The first byte and one aggregate of the execution settings were induced in the first phase.
    instrument=get("learned")["spec"]["observer"]
    history=[]
    unresolved=list(range(len(rows)))
    # Vary the bound in the discovered slice until its first separating prefix.
    for size in range(1,1+max(len(row[side]["s"]) for row in rows for side in (0,1))):
        expr=instrument["identity"].replace("[:1]","[:"+str(size)+"]")
        config=instrument["configuration"]
        f=parse("def inspect(s,p): return ("+expr+","+config+")","inspect")
        pending=[]
        for i in unresolved:
            a,b=rows[i]
            sa,pa=observe(f,a)
            sb,pb=observe(f,b)
            if sa!=sb:
                history.append(dict(pair=i,kind="statement",prefix=size))
            elif a["s"]==b["s"] and pa!=pb:
                history.append(dict(pair=i,kind="settings",prefix=size))
            else:
                pending.append(i)
        unresolved=pending
        if not pending:
            break
    return dict(trace=history,unresolved=unresolved)


def collisions():
    rows=[]
    for a,b,pa,pb in [
        ("grab n (pairUp xs ys)","omitN n (pairUp xs ys)","frozen","frozen"),
        ("omitN x (omitN y z)","omitN x (omitN y z)","frozen","diagnostic-only"),
        ("omitN w (omitN x (omitN y z))","omitN w (omitN x (omitN y z))","frozen","diagnostic-only"),
        ("grab n xs","grip n xs","frozen","frozen"),
        ("ab","ba","run","run"),
        ("abc","abc","ab","ba")]:
        rows.append([dict(s=list(s.encode()),p=list(p.encode())) for s,p in ((a,pa),(b,pb))])
    return acquire(rows)
