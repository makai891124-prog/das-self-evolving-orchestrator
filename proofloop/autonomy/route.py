"""Measure when the benefit of a different starting basin outweighs local repair."""
from hashlib import sha256
import json
from math import log1p
from pathlib import Path
from random import Random

import networkx as nx

from . import transfer as t


def describe(start):
    return len(start),len(start[0]),sum(z!=0 for row in start for z in row)


def compare(g, start, index, seed, data):
    scores = []
    for k in ("from","chosen"):
        p = data[k]
        result,cost = t.ts.attempt(start,data["expression"],p["action"],p["rule"],3*len(start[0]),seed)
        if result:
            raw = [result[i][j] for e in sorted(tuple(sorted(e)) for e in g.edges())
                   for i,j in (index[frozenset(e)],)]
            if not t.check(g,raw):
                raise RuntimeError("spurious solution")
        scores.append((int(result is not None),cost))
    return scores


def memory(policy):
    # The first test is now development data. Retain paired contrasts by shape only.
    archive = {}
    for i,(_,_,g) in enumerate(t.sources()):
        start,index = t.grid(g,186431+i)
        first,second = compare(g,start,index,891527+i,policy)
        v = archive.setdefault(describe(start),[0,0,0])
        v[0] += 1
        v[1] += first[0]-second[0]
        v[2] += first[1]-second[1]
    return sorted(archive.items())


def route(shape,archive):
    # Equal weight per occupied shape, bounded preference for fewer evaluations.
    # Inverse squared distance in log coordinates. No target evaluations here.
    pressure = 0.0
    for anchor,(count,delta,calls) in archive:
        d2 = sum((log1p(x)-log1p(y))**2 for x,y in zip(shape,anchor))
        pressure += (delta - 0.1*calls/(3*anchor[1])) / count / (.01+d2)
    return 0 if pressure>0 else 1


def unseen():
    for g in nx.nonisomorphic_trees(13):
        yield "new_trees_target" if t.tree_target(g) else "new_trees_other",g
    for n in range(18,34):
        for k in range(1,7):
            g = nx.complete_bipartite_graph(n,n+k)
            rng = Random(214303+n*10+k)
            edges = sorted(g.edges())
            rng.shuffle(edges)
            for u,v in edges:
                if min(g.degree(u),g.degree(v))>15 and rng.random()<0.18:
                    g.remove_edge(u,v)
            yield "new_dense",g
    for r in (2,3,4):
        for n in (31,43,59,67):
            for _ in range(12):
                yield "new_rectangles",nx.complete_bipartite_graph(r,n)


def replay_old():
    # Use exactly the grids and random-swap seeds of cycle.recover, now exposed.
    rng = Random(778237)
    for r,s in [(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(3,9),(4,10)]:
        g = nx.complete_bipartite_graph(r,s)
        _,index = t.grid(g,0)
        for i in range(200):
            labels = rng.sample(range(1,r*s+1),r*s)
            yield g,[labels[j*s:(j+1)*s] for j in range(r)],index,100000*r+1000*s+i


def experiment():
    policy = t.freeze()
    archive = memory(policy)
    out = {}

    def evaluate(name,g,start,index,seed):
        entry = out.setdefault(name,dict(cases=0,solved=[0]*3,calls=[0]*3,first_selected=0,
                                         gained_over_second=0,lost_from_second=0))
        chosen = route(describe(start),archive)
        results = compare(g,start,index,seed,policy)
        results.append(results[chosen])
        entry["first_selected"] += chosen==0
        entry["cases"] += 1
        for j,(ok,cost) in enumerate(results):
            entry["solved"][j] += ok
            entry["calls"][j] += cost
        gain = results[-1][0]-results[1][0]
        entry["gained_over_second"] += gain>0
        entry["lost_from_second"] += gain<0

    for i,(name,g) in enumerate(unseen()):
        evaluate(name,g,*t.grid(g,711371+i),336713+i)
    for old in replay_old():
        evaluate("old_1600_replay",*old)
    return dict(archive_shapes=len(archive),archive_sha256=sha256(json.dumps(archive).encode()).hexdigest(),
                order=["shuffle","nonworsening","archive"],groups=out)


if __name__ == "__main__":
    print(json.dumps(experiment(),indent=2))
