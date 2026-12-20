"""Use observable dependencies of failed predicates, with paired fixed-budget trials."""
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
import json
from .induce import sources, parse, run, recover
from ..autonomy.transfer import check,nx


@lru_cache(maxsize=40)
def catalog(m):
    """Probe generated functions on inert metadata. Keep distinct positional permutations only."""
    labels = list(range(m))
    identity = tuple(labels)
    found = {}
    for name,item in sources().items():
        if not name.startswith(("operator","move","orbit")):
            continue
        try:
            fn = parse(item["text"],"move")
            for t in range(min(40,m*2)):
                p = run(fn,[],labels,t)
                if (type(p)==list and all(type(a)==int for a in p) and
                    sorted(p)==labels and tuple(p)!=identity):
                    found.setdefault(tuple(p),name)
        except Exception:
            continue
    return tuple(found.items())


def view(judge,E,L):
    observed,comparisons = [],[]
    accepted = run(judge[0],E,L,observation=observed,comparisons=comparisons)
    distance = dict(comparisons)[judge[1]]
    if accepted!=(distance==0):
        raise ValueError("contradictory critic")
    # The trace links inputs to elements consumed by a cardinality check.
    # This is diagnostic attribution for the selected program only.
    hot = set()
    for values,reads in observed:
        totals = Counter(values)
        if len(values)-len(totals)==distance:
            for i,x in enumerate(values):
                if totals[x]>1:
                    hot.update(reads[i])
    return distance,sorted(hot)


def load_judge(d):
    return parse(d["program"],"valid"), d["comparison_line"]


def apply(mode,seed,rng,current,hot,order,seen):
    if mode=="shuffle":
        rng.shuffle(seed)
        trial = seed[:]
        for j,p in enumerate(order):
            trial[p] = seed[j]
        return trial
    if mode=="legacy":
        u,v = rng.sample(order,2)
        result = current[:]
        result[u],result[v] = result[v],result[u]
        return result
    focus = "focus" in mode
    for _ in range(8):
        if "model" in mode and catalog(len(current)):
            mapping,_ = rng.choice(catalog(len(current)))
            trial = [current[i] for i in mapping]
            if focus and hot and all(current[i]==trial[i] for i in hot):
                continue
        else:
            # Existing swap, optionally redirected to an input of a failed comparison.
            u = rng.choice(hot if focus and hot else order)
            v = rng.choice(order)
            if u==v:
                continue
            trial = current[:]
            trial[u],trial[v] = trial[v],trial[u]
        if tuple(trial) not in seen:
            return trial
    return apply("legacy",seed,rng,current,hot,order,seen)


def search(row,judge,main,alt=None,threshold=None,retain=6,log=None,decay=None,bonus=0):
    start,E,cap = row["initial"],row["edges"],row["budget"]
    state,seed = start[:],[start[i] for i in row["order"]]
    rng = Random(row["seed"])
    order = row["order"]
    energy,hot = view(judge,E,state)
    calls,stale = 1,0
    best = energy
    seen = {tuple(state)}
    mass = [0.0]*len(state)
    visits = [0]*len(state)
    while energy and calls<cap:
        switch = alt is not None and stale>=threshold
        mode = alt if switch else main
        if decay is not None:
            # Affinity to a failed comparison fades after the corresponding input stops
            # contributing to failures. Novelty is based on actual attempted writes.
            mass = [x*decay for x in mass]
            for i in hot:
                mass[i] += 1/len(hot)
        if switch and decay is not None and hot:
            # Viewing candidates costs no objective calls. Query exactly one.
            pool = [apply(mode,seed,rng,state,hot,order,seen) for _ in range(8)]
            def utility(p):
                changed = [i for i,x in enumerate(p) if x!=state[i]]
                return (tuple(p) not in seen,
                        sum(mass[i]+bonus/(1+visits[i]) for i in changed)/max(1,len(changed)))
            candidate = max(pool,key=utility)
        else:
            candidate = apply(mode,seed,rng,state,hot,order,seen)
        if decay is not None:
            for i,x in enumerate(candidate):
                visits[i] += x!=state[i]
        score,affected = view(judge,E,candidate)
        seen.add(tuple(candidate))
        calls+=1
        if log is not None:
            log.append((mode,energy,score,len(hot),stale))
        if score==0 or mode=="shuffle" or (retain & (1 << (1+(score<energy)-(score>energy)))):
            state,energy,hot = candidate,score,affected
        stale = 0 if switch or energy<best else stale+1
        best = min(best,energy)
    if energy==0:
        g = nx.Graph()
        g.add_edges_from(E)
        if not check(g,state):
            raise ValueError("invalid result")
        return state,calls
    return None,calls


def audit(cases,judge,rule):
    hits = cost = 0
    by = defaultdict(lambda:[0,0])
    answers = []
    for r in cases:
        z,n = search(r,judge,**rule)
        if n>r["budget"]:
            raise ValueError("budget exceeded")
        if rule["main"]=="legacy" and len(rule)==1 and "second" in r and [z,n]!=r["second"]:
            raise ValueError("control drift")
        if rule=={"main":"shuffle"} and "first" in r and [z,n]!=r["first"]:
            raise ValueError("shuffle drift")
        hits += z is not None
        cost += n
        by[r["outcome"]][0] += int(z is not None)
        by[r["outcome"]][1] += 1
        answers.append([int(z is not None),n])
    return dict(rule=rule,hits=hits,calls=cost,by=dict(by)),answers


def rank(p):
    return (-p["hits"],p["calls"],str(sorted(p["rule"].items())))


def train(d):
    cases,_ = recover()
    judge = load_judge(d)
    focus = [r for r in cases if r["outcome"]!="both_pass"]
    zero = [dict(main=m) for m in ("legacy","shuffle","novel","focus","model","model_focus")]
    trace = []
    def tournament(options):
        entries = [audit(focus,judge,p)[0] for p in options]
        winner = min(entries,key=rank)
        trace.append({"scores":entries,"winner":winner["rule"]})
        print("selected",winner,flush=True)
        return winner["rule"]
    first = tournament(zero)
    # Search for exit conditions only after finite failures.
    if trace[-1]["scores"] and max(p["hits"] for p in trace[-1]["scores"])<len(focus):
        alternatives = [p["main"] for p in zero if p!=first]
        rules = [first]+[dict(first,alt=m,threshold=b) for m in alternatives for b in (1,2,4)]
        second = tournament(rules)
    else:
        second = first
    if max(p["hits"] for p in trace[-1]["scores"])<len(focus):
        third = tournament([dict(second,retain=b) for b in range(8)])
    else:
        third = second
    # Require a full retrospective audit separately from the difficult subset.
    tested = []
    for r in zero+[second,third]:
        if not any(x["rule"]==r for x in tested):
            tested.append(audit(cases,judge,r)[0])
    top = min(tested,key=rank)
    return dict(operators={str(m):dict(Counter(n for _,n in catalog(m))) for m in range(7,12)},
                rounds=trace,full=tested,champion=top["rule"])


if __name__=="__main__":
    from pathlib import Path
    import sys
    result = train(json.loads(Path(sys.argv[1]).read_bytes()))
    Path(sys.argv[2]).write_text(json.dumps(result,indent=2),encoding="utf8")
