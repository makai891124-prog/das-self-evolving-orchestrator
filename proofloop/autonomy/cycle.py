"""One finite foreground run keyed by public source and protocol, including an independent test."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import json
import sys

from . import evolve, sieve, vantage


def atlas(table,moves):
    import networkx as nx
    seen = []
    for i,g in enumerate(nx.graph_atlas_g()):
        if len(g)<3 or not nx.is_connected(g) or not nx.is_bipartite(g):
            continue
        left,right = sorted(nx.bipartite.sets(g),key=len)
        if g.number_of_edges() != len(left)*len(right):
            continue
        r,s = len(left),len(right)
        ok,_ = evolve.solve(r,s,table,moves,s)
        seen.append([i,r,s,ok])
    return {"source":"NetworkX graph atlas","cases":seen,"passed":sum(x[-1] for x in seen)}


def recover(table,selected,options,first):
    from itertools import product
    from random import Random
    # Re-evaluate earlier discarded actions only after a counterexample.
    options = [o["moves"] for o in options]
    known = [(r,s) for s in range(4,15) for r in range(4,s+1)]
    failed = [(r,s) for _,r,s,ok in first["cases"] if not ok]
    if not failed:
        return {"action":"retain"}
    cases = known + failed
    trials = {(r,s,m):evolve.solve(r,s,table,m,s) for r,s in cases for m in options}

    def features(r,s):
        return r,s,s-r,r*s,r%2,s%2

    def choose(rule,r,s):
        i,x,l,h = rule
        return l if features(r,s)[i] <= x else h

    def score(rule):
        obs = [trials[r,s,choose(rule,r,s)] for r,s in cases]
        return sum(not x[0] for x in obs),sum(x[1] for x in obs),int(rule[2]!=rule[3])

    rules = ((i,x,l,h) for i,col in enumerate(zip(*(features(*a) for a in cases)))
             for x in sorted(set(col)) for l,h in product(options,repeat=2))
    candidate = min(rules,key=score)
    base = (0,0,selected,selected)
    repairs = sum(bool(evolve.solve(r,s,table,choose(candidate,r,s),s)[0])
                  for _,r,s,_ in first["cases"])
    regressions = [(r,s) for r,s in known if trials[r,s,selected][0] and
                   not trials[r,s,choose(candidate,r,s)][0]]
    # These new label permutations stress the learned policy. They are synthetic.
    rng = Random(775112)
    counts = [0,0,0,0]
    for r,s in [(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(4,7),(5,8)]:
        for _ in range(100):
            values = rng.sample(range(1,r*s+1),r*s)
            A = [values[i*s:(i+1)*s] for i in range(r)]
            old = evolve.solve(r,s,table,selected,s,start=A)[0]
            new = evolve.solve(r,s,table,choose(candidate,r,s),s,start=A)[0]
            counts[2*int(old)+int(new)] += 1
    promote = not regressions and score(candidate)<score(base) and counts[2]==0
    extra = None
    if not promote:
        # A rejected replacement can be a secondary tactic. Never displace a success.
        # Charge every call including a second evaluation of the starting matrix.
        def portfolio(r,s,A,use_backup,cap):
            ok,cost = evolve.solve(r,s,table,selected,cap,start=A)
            if ok or not use_backup or cost >= cap:
                return ok,cost
            alt = choose(candidate,r,s)
            if alt == selected:
                return ok,cost
            won,extra_cost = evolve.solve(r,s,table,alt,cap-cost,start=A)
            return won,cost+extra_cost
        # Same total cap for both. This branch can be starved by an expensive incumbent.
        extra = []
        # Stop increasing the cap as soon as the fallback adds coverage or is exhausted.
        for multiplier in (2,3,4):
            sample = Random(822115)
            e = {"cap_per_column":multiplier,"cases":0,"success":[0,0],"calls":[0,0],"lost":0,"gained":0}
            for r,s in [(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(4,7),(5,8)]:
                for _ in range(100):
                    labels = sample.sample(range(1,r*s+1),r*s)
                    grid = [labels[i*s:(i+1)*s] for i in range(r)]
                    results = [portfolio(r,s,grid,b,multiplier*s) for b in (False,True)]
                    e["cases"] += 1
                    for k,(hit,cost) in enumerate(results):
                        if cost>multiplier*s:
                            raise RuntimeError("budget exceeded")
                        e["success"][k] += int(hit)
                        e["calls"][k] += cost
                    e["lost"] += int(results[0][0] and not results[1][0])
                    e["gained"] += int(results[1][0] and not results[0][0])
            e["atlas_replay"] = sum(portfolio(r,s,None,True,multiplier*s)[0]
                                    for _,r,s,_ in first["cases"])
            extra.append(e)
            if e["gained"] and not e["lost"]:
                # New random labels and untouched shapes for the two-row branch.
                held = Random(778237)
                audit = {"cases":0,"success":[0,0,0],"calls":[0,0,0],"lost":0}
                for r,s in [(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(3,9),(4,10)]:
                    for i in range(200):
                        labels = held.sample(range(1,r*s+1),r*s)
                        A = [labels[j*s:(j+1)*s] for j in range(r)]
                        res = [portfolio(r,s,A,b,multiplier*s) for b in (False,True)]
                        res.append(evolve.solve(r,s,table,(),multiplier*s,seed=100000*r+1000*s+i,start=A))
                        audit["cases"] += 1
                        audit["lost"] += int(res[0][0] and not res[1][0])
                        for k,(ok,calls) in enumerate(res):
                            audit["success"][k] += int(ok)
                            audit["calls"][k] += calls
                e["fresh_labels"] = audit
                e["decision"] = ("eligible_for_more_tests" if not audit["lost"] and
                                 audit["success"][1] > max(audit["success"][0],audit["success"][2])
                                 else "do_not_promote")
                break
    return dict(rule=candidate,features=["rows","columns","difference","area","row_parity","col_parity"],
                baseline=score(base),proposal=score(candidate),atlas_replay=repairs,
                regressions=regressions,stress_neither_new_only_old_only_both=counts,
                decision="promote" if promote else "keep_incumbent",fallback=extra)


def cycle(large=False):
    table,checks = evolve.combine()
    moves,options = evolve.evolve_moves(table)
    graphs = evolve.holdout(table,moves)
    graphs["atlas"] = atlas(table,moves)
    graphs["recovery"] = recover(table,moves,options,graphs["atlas"])
    masks,repairs = sieve.train()
    audit = sieve.run(50000,masks,audit=True)
    events = []
    selected = masks
    for dev in (18000,50000):
        with redirect_stdout(StringIO()):
            result = vantage.benchmark(False,dev)
        # Ties everywhere mean this sample cannot separate methods.
        flat = all(r["optimal"] == len(result["scores"][k]) for k,r in result["summary"].items())
        events.append({"event":"uninformative" if flat else "compare", "evaluation":result})
        if flat:
            continue
        if result["proposed_cost"] < result["prior_cost"]:
            selected = result["proposed"]
        break
    # Use a fresh, disjoint band of primitive hypotenuses above 50k for acceptance.
    band = independent_band(masks,selected)
    if band["adopt"]:
        masks = selected
    replay = sieve.run(1000000 if large else 50000,masks)
    return dict(verifier=table,conflicts=checks,search_options=options,graph=graphs,
                square_repair=repairs,direct_reference=audit,events=events,band=band,replay=replay,
                points_confirmed=None,automated_submission=False)


def independent_band(before,after):
    t,term,_ = evolve.synthesize()
    forms = sieve.clauses()
    ts = [(p,a) for p,a in sieve.offsets(95000) if a>50000**2]
    def probe(primes):
        active = sieve.initial(ts)
        for m in primes:
            keep = sieve.rows(ts,m,evolve.compile_mask(t,term,m),forms)
            active = [(i,b&keep[i]) for i,b in active if b&keep[i]]
        return sum(b.bit_count() for i,b in active),[(i,j) for i,b in active
                   for j in sieve.indices(b) if sieve.exact_pair(ts[i],ts[j],forms)]
    old,old_hits = probe(before)
    new,new_hits = probe(after)
    direct = [(i,j) for i,stop in sieve.intervals(ts) for j in range(i+1,stop)
              if sieve.exact_pair(ts[i],ts[j],forms)]
    if not old_hits == new_hits == direct:
        raise ValueError("holdout regression")
    return dict(denominators="(50000,95000] for both inputs",prior=before,proposal=after,
                pairs=sum(stop-i-1 for i,stop in sieve.intervals(ts)),surviving=[old,new],
                witnesses=direct,adopt=new<old and len(after)<=len(before))


def once(dest,large=False):
    import networkx
    here = Path(__file__).resolve().parent
    files = [here/f for f in ("cycle.py","evolve.py","proposed.py","vantage.py","sieve.py",
                              "seeds.json","reduction.lean")]
    identity = {f.name:sha256(f.read_bytes().replace(b"\r\n",b"\n")).hexdigest() for f in files}
    identity.update(large=large, networkx=networkx.__version__)
    digest = lambda x: sha256(json.dumps(x,sort_keys=True).encode()).hexdigest()
    dest.mkdir(parents=True,exist_ok=True)
    target = dest / (digest(identity)+".json")
    if target.exists():
        data = json.loads(target.read_text(encoding="utf8"))
        if data["identity"] != identity or data["digest"] != digest(data["report"]):
            raise ValueError("damaged receipt")
        return "duplicate",target
    report = cycle(large)
    content = dict(identity=identity,digest=digest(report),report=report)
    with target.open("x",encoding="utf8") as f:
        json.dump(content,f,indent=2)
    return "new",target


if __name__ == "__main__":
    print(*once(Path(sys.argv[1]),"--large" in sys.argv))
