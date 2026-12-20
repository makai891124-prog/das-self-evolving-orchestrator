"""Replay all previous tree cases before selecting any disagreements."""
from hashlib import sha256
import json
from pathlib import Path
from random import Random
from ..autonomy import transfer as t
from ..autonomy import trace_search as ts


def recover():
    frozen = t.freeze()
    archive = json.loads(Path(t.__file__).with_name("edge-labels.json").read_bytes())
    rows = []
    for i,(name,ident,g) in enumerate(t.sources()):
        if name != "trees_target":
            continue
        grid,lookup = t.grid(g,186431+i)
        edges = sorted(tuple(sorted(e)) for e in g.edges())
        order = [lookup[frozenset(e)] for e in edges]
        encode = lambda a:[a[x][y] for x,y in order] if a else None
        pair = []
        for mode in ("from","chosen"):
            p = frozen[mode]
            result,cost = ts.attempt(grid,frozen["expression"],p["action"],p["rule"],
                                     3*len(grid[0]),891527+i)
            labels = encode(result)
            if labels is not None and not t.check(g,labels):
                raise ValueError("invalid historical output")
            pair.append([labels,cost])
        if pair[1][0] != archive.get(name+"/"+ident):
            raise ValueError("historical replay changed")
        key = ("both_fail","loss","gain","both_pass")[int(bool(pair[0][0]))+2*int(bool(pair[1][0]))]
        rows.append(dict(case=ident,edges=edges,initial=encode(grid),budget=3*len(grid[0]),
                         seed=891527+i,order=[order.index(p) for p in sorted(order)],outcome=key,
                         first=pair[0],second=pair[1]))
    counts = {k:sum(r["outcome"] == k for r in rows) for k in ("both_fail","loss","gain","both_pass")}
    if list(counts.values()) != [17,39,49,540]:
        raise ValueError(counts)
    return rows,counts


def trace(row):
    """Reconstruct every nonworsening proposal using the original draw order."""
    values = row["initial"][:]
    edges = row["edges"]
    def weights(a):
        out = [0]*(len(a)+1)
        for (u,v),z in zip(edges,a):
            out[u] += z
            out[v] += z
        return out
    rng = Random(row["seed"])
    states = []
    measure = lambda a:len(set(weights(a)))
    for i in range(row["second"][1]-1):
        a,b = rng.sample(row["order"],2)
        p = values[:]
        p[a],p[b] = p[b],p[a]
        accepted = measure(p)>=measure(values)
        if accepted:
            values = p
        states.append((a,b,accepted,weights(values)))
    if row["second"][0] and values != row["second"][0]:
        raise ValueError("transition replay changed")
    return states


if __name__ == "__main__":
    rows,counts = recover()
    for r in rows:
        trace(r)
    print(counts,sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest())
