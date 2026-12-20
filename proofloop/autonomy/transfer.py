"""Apply a frozen policy to out-of-family graphs without training on any result."""
from hashlib import sha256
from pathlib import Path
from random import Random
import json
import sys

import networkx as nx

from . import trace_search as ts

FROZEN = "13ed98c1f2f2e4811c35ed6d46af455928d28e231fb23dac5d787d8490711116"


def freeze():
    data = Path(__file__).with_name("policy_frozen.json").read_bytes().replace(b"\r\n",b"\n")
    if sha256(data).hexdigest() != FROZEN:
        raise ValueError("policy changed")
    return json.loads(data)


def tree_target(g):
    # The union of the three hypotheses of the live Goldbach tree task.
    even = {x for x,d in g.degree if d%2 == 0}
    core = g.subgraph(x for x,d in g.degree if d>=2)
    h = g.subgraph(even)
    return (all(d<=2 for _,d in core.degree) or sum(d>=3 for _,d in g.degree)<=1
            or (all(d<=2 for _,d in h.degree) and len(even)<=h.number_of_edges()+1))


def sources():
    for i,g in enumerate(nx.graph_atlas_g()):
        if len(g)<3 or not nx.is_connected(g) or not nx.is_bipartite(g):
            continue
        a,b = nx.bipartite.sets(g)
        if len(a)*len(b) != g.number_of_edges():
            yield "atlas_irregular",str(i),g
    for n in range(8,13):
        for i,g in enumerate(nx.nonisomorphic_trees(n)):
            group = "trees_target" if tree_target(g) else "trees_other"
            yield group,f"{n}.{i}",g
    # Synthetic dense graphs satisfying the minimum-degree condition by construction.
    for n in range(16,33):
        for k in range(1,n-14):
            g = nx.complete_bipartite_graph(n,n)
            g.remove_edges_from((i,n+(i+d)%n) for i in range(n) for d in range(k))
            if min(dict(g.degree).values())<15:
                raise ValueError("degree")
            yield "synthetic_dense",f"{n}.{k}",g
    for n in (39,47,53,61,73,83):
        for i in range(24):
            yield "synthetic_long",f"{n}.{i}",nx.complete_bipartite_graph(2,n)


def grid(g, seed):
    a,b = sorted([sorted(k) for k in nx.bipartite.sets(g)],key=lambda k:(len(k),k))
    cells = [[0]*len(b) for _ in a]
    loc = [(i,j) for i,x in enumerate(a) for j,y in enumerate(b) if g.has_edge(x,y)]
    order = Random(seed).sample(range(1,len(loc)+1),len(loc))
    for (i,j),v in zip(loc,order):
        cells[i][j] = v
    return cells, {frozenset((a[i],b[j])):(i,j) for i,j in loc}


def check(g, labels):
    """External contract on a graph. No matrices, model predicates or inferred scores."""
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    if (len(edges)!=len(labels) or any(type(v) is not int for v in labels)
            or sorted(labels)!=list(range(1,len(edges)+1))):
        return False
    weighted = nx.Graph()
    weighted.add_nodes_from(g)
    weighted.add_weighted_edges_from((u,v,x) for (u,v),x in zip(edges,labels))
    return len(set(dict(weighted.degree(weight="weight")).values())) == len(g)


def run():
    data = freeze()
    methods = [("one_swap","swap",0),("walk","swap",7),
               ("first",data["from"]["action"],data["from"]["rule"]),
               ("second",data["chosen"]["action"],data["chosen"]["rule"])]
    summary,certs = {},{}
    for idx,(name,ident,g) in enumerate(sources()):
        s = summary.setdefault(name,dict(cases=0,solved=[0]*4,calls=[0]*4,
                                         neither_first_second_both=[0]*4))
        s["cases"] += 1
        start,lookup = grid(g,186431+idx)
        outcomes = []
        for j,(title,action,rule) in enumerate(methods):
            result,n = ts.attempt(start,data["expression"],action,rule,3*len(start[0]),891527+idx)
            s["calls"][j] += n
            outcomes.append(result is not None)
            if result is not None:
                labels = []
                for x,y in sorted(tuple(sorted(e)) for e in g.edges()):
                    u,v = lookup[frozenset((x,y))]
                    labels.append(result[u][v])
                if not check(g,labels):
                    raise ValueError(("invalid certificate",name,ident,title))
                if title == "second":
                    certs[name+"/"+ident] = labels
                s["solved"][j] += 1
        s["neither_first_second_both"][int(outcomes[2])+2*int(outcomes[3])] += 1
    digest = sha256(json.dumps(certs,sort_keys=True).encode()).hexdigest()
    return dict(methods=methods,networkx=nx.__version__,policy=FROZEN,
                summary=summary,witnesses=len(certs),sha256=digest),certs


if __name__ == "__main__":
    results,certificates = run()
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open("x",encoding="utf8") as f:
            json.dump(certificates,f,sort_keys=True)
    print(json.dumps(results,indent=2))
