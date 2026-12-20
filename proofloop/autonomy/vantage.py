"""Test the mountain hypothesis on sets of prime filters learned from a real failure."""
from itertools import combinations
from random import Random
from statistics import median
import json
import sys

from .sieve import clauses, offsets, rows, initial, train, run
from .evolve import compile_mask, synthesize


def landscape(bound, seed, width=20):
    t,term,_ = synthesize()
    ts = offsets(bound)
    base = initial(ts)
    forms = clauses()
    data = {}
    for p in range(3,192,2):
        if any(p%d==0 for d in range(2,int(p**.5)+1)):
            continue
        table = rows(ts,p,compile_mask(t,term,p),forms)
        # Pack each row into its own block. Padding zeros never count as survivors.
        blocks = [(table[i]&b).to_bytes((b.bit_length()+7)//8,'little') for i,b in base]
        data[p] = int.from_bytes(b''.join(blocks),'little')
    best = sorted(data,key=lambda p:(data[p].bit_count(),p))
    bank = sorted(list(dict.fromkeys(list(seed)+best))[:width])
    def count(key):
        a,b,c,d,e = key
        return (data[a] & data[b] & data[c] & data[d] & data[e]).bit_count()
    return bank,count


def search(mode, start, keys, bank, evaluate, budget, rng):
    path = {}
    point = start
    transitions = 0
    while len(path)<budget:
        if mode == "random":
            point = rng.choice(keys)
            while point in path:
                point = rng.choice(keys)
        path[point] = evaluate(point)
        if mode=="random" or len(path)==budget:
            continue
        # Best single substitution. If no strictly lower neighbor is available, look farther.
        nearby = sorted({tuple(sorted(set(point)-{p}|{q})) for p in point for q in bank if q not in point})
        for step in nearby:
            if len(path)>=budget:
                break
            if step not in path:
                path[step] = evaluate(step)
        seen = [point]+[k for k in nearby if k in path]
        next_point = (max(seen,key=lambda k:-path[k]) if mode=="inverted"
                      else min(seen,key=path.get))
        if path[next_point] < path[point]:
            point = next_point
            continue
        if len(path)>=budget:
            break
        transitions += 1
        if mode in ("local","inverted"):
            break
        pool = [k for k in rng.sample(keys,72) if k not in path]
        if not pool:
            break
        if mode == "restart":
            point = pool[0]
        else:
            # Similarity is overlap between sets. Count votes only from the observed archive.
            peaks = sorted(path,key=path.get)[:12]
            def score(k):
                a = set(k)
                distances = [5-len(a.intersection(p)) for p in peaks]
                novelty = min(distances)/5
                attraction = sum(1/((1+d*d)*(1+path[p]-path[peaks[0]]))
                                 for p,d in zip(peaks,distances))/len(peaks)
                return attraction + 0.2*novelty
            point = max(pool,key=score)
    return min(path,key=path.get),path,transitions


def benchmark(large=False,dev=18000):
    seed,_ = train()
    assert len(seed)==5
    bank,count = landscape(dev,seed)
    keys = list(combinations(bank,5))
    # Shared deterministic memoization hides unqueried scores from every policy.
    cache = {}
    def query(key):
        if key not in cache:
            cache[key] = count(key)
        return cache[key]
    results = {}
    best_set = None
    for mode in ["local","inverted","random","restart","peaks"]:
        records = []
        for i in range(12):
            rng = Random(8100+i)
            start = rng.choice(keys)
            best,path,hops = search(mode,start,keys,bank,query,320,rng)
            if mode=="inverted":
                _,other,_ = search("local",start,keys,bank,query,320,rng)
                if list(path.items()) != list(other.items()):
                    raise ValueError("trajectory mismatch")
            records.append((query(best),len(path),hops))
            if mode == "peaks" and (best_set is None or query(best)<query(best_set)):
                best_set = best
        results[mode] = records
    # Only AFTER selection measure the exhaustive reference for this restricted bank.
    oracle = min(keys,key=query)
    score = query(oracle)
    record = {k:dict(optimal=sum(r[0]==score for r in rows),
                     median=median(r[0] for r in rows),calls=median(r[1] for r in rows))
              for k,rows in results.items()}
    report = dict(dev=dev,bank=bank,states=len(keys),prior=seed,prior_cost=query(tuple(seed)),
                          optimal_cost=score,reference=oracle,proposed=best_set,proposed_cost=query(best_set),
                          summary=record,scores=results)
    print(json.dumps(report),flush=True)
    for n in ([50000,500000,1000000] if large else [50000]):
        for primes in [seed,best_set]:
            print(json.dumps(dict(primes=primes,**run(n,primes))),flush=True)
    return report


if __name__ == "__main__":
    benchmark("--large" in sys.argv,50000 if "--harder" in sys.argv else 18000)
