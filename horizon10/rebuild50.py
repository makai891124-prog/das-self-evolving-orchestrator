"""One OA(100,4,10,2) projection change. Late reconstruction versus cached actions."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import json
import subprocess
import sys

from .value49 import (
    ROOT, ID, AXES, BORDERS, H, canonical, classify, digits, fit_order, joint,
    maps, parts, relative, score,
)

BASE = json.loads((ROOT / "value49.json").read_bytes())["rows"]
CACHE = ROOT.parent / "state/audit/remote50/rebuild"
MATE = ROOT.parent / "combinatorics/MateCheck.cs"


def tupled(q):
    return tuple(map(int, q))


def projections(q,w):
    """Three other 3-coordinate projections of a Latin square with an orthogonal mate."""
    assert len(set(zip(q,w))) == 100
    for i,j in combinations(range(3),2):
        a=[None]*100
        for b,v in enumerate(q):
            z=(b//10,b%10,v)
            a[10*z[i]+z[j]]=w[b]
        assert None not in a
        yield tuple(a)


def expand(entries):
    old = {v["pivot"] for v in BASE}
    hits = Counter()
    sources = {}
    aut = {}
    for i,(q,lines,mates) in enumerate(entries):
        assert (q,lines,len(set(mates)))==(BASE[i]["pivot"],BASE[i]["lines"],BASE[i]["mates"])
        assert len(set(mates))==len(mates)
        for j,w in enumerate(sorted(mates)):
            for k,a in enumerate(projections(tupled(q),tupled(w))):
                p,g=canonical(a)
                t=digits(p)
                hits[t]+=1
                assert aut.setdefault(t,g)==g
                if t not in old:
                    sources.setdefault(t,[i,j,k])
    assert sum(hits.values())==3*sum(r["mates"] for r in BASE)
    return dict(touched=len(hits),old=sum(hits[t] for t in old),
                new={t:[aut[t],hits[t],*sources[t]] for t in sorted(sources)})


COMMAND = """
$ErrorActionPreference="Stop"
Add-Type -Path ([Console]::ReadLine()) -CompilerOptions '/optimize'
while($null -ne ($q=[Console]::ReadLine())){
    $m=[MateCheck]::new($q)
    [Console]::WriteLine($q+" "+$m.Lines+" "+($m.Mates -join ","))
}
"""


def covers(squares):
    """Unrestricted OA extensions via column-first dancing links, one C# worker."""
    with subprocess.Popen(
        ["pwsh","-NoProfile","-NonInteractive","-Command",COMMAND],
        stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,
    ) as worker:
        worker.stdin.write(str(MATE)+"\n")
        for k,q in enumerate(squares):
            worker.stdin.write(q+"\n")
            worker.stdin.flush()
            p,n,rest=worker.stdout.readline().rstrip("\r\n").split(" ")
            assert p==q
            ws=rest.split(",") if rest else []
            assert all(len(set(zip(w,p)))==100 for w in ws)
            for a,b in combinations(ws,2):
                if score(a,b)==100:
                    print("Complete unrestricted triple",p,a,b,flush=True)
            yield p,int(n),sorted(ws)
            if k%200==0:
                print("centers",k,flush=True)
        worker.stdin.close()
        assert worker.wait()==0


def masks(d):
    """For each distinct action, bit i records that i is in a length-2 cycle."""
    return tuple(sorted(sum(1 << i for i in sum(parts(p)[1:3], [])) for p in d))


def anchor(q, ws, g, scenes, index):
    """Count all normalized corner placements and explicitly reconstruct all double contacts."""
    pairs = Counter(score(a,b) for a,b in combinations(ws,2))
    hist = Counter()
    contacts = Counter()
    explicit = {}
    q = tupled(q)
    ws = [tupled(w) for w in ws]
    for axes,(s,order) in zip(AXES,maps(q)):
        local = [tuple(w[i] for i in order) for w in ws]
        for r,c in product(ID,repeat=2):
            f=relative(s[10*r:10*r+10],s[c::10])
            d=classify(f,local,r,c)
            n=len(d)
            hist[n]+=1
            if n<2:
                continue
            key=masks(d)
            if key not in scenes:
                scenes[key]=[0, [index,digits(axes),r,c]]
            scenes[key][0]+=1
            groups=defaultdict(list)
            for p in d:
                groups[tuple(sorted(parts(p)[3]))].append(p)
            for group in groups.values():
                for pa,pb in permutations(group,2):
                    for t in range(3):
                        u,v=sorted({0,1,2}-{t})
                        x=relative(BORDERS[t],BORDERS[u])
                        y=relative(BORDERS[t],BORDERS[v])
                        for h in joint(pa,pb,x,y):
                            val,i,j=max((score(local[i],local[j]),i,j)
                                        for i,j in product(d[pa],d[pb]))
                            triple=fit_order([s,local[i],local[j]],(r,c),(t,u,v),False,h)
                            assert score(triple[t],triple[u])==score(triple[t],triple[v])==100
                            assert score(triple[u],triple[v])==val
                            contacts[val]+=1
                            record=(val,tuple(map(digits,triple)))
                            before=explicit.setdefault((t,digits(triple[t])),record)
                            assert before[0]==val
                            if val==100:
                                print("SOLVED",record,flush=True)
    assert sum(hist.values())==600
    assert all(x%g==0 for x in contacts.values())
    assert Counter(x[0] for x in explicit.values())=={v:n//g for v,n in contacts.items()}
    slots=3*2*40*sum(k*v for k,v in hist.items())
    assert slots%g==0 and (600*3*H)%g==0
    both=len(explicit)
    return dict(peak=max(pairs,default=None),pairs=pairs,
                unique=[600*3*H//g-slots//g+both,slots//g-2*both,both],
                hist=hist,contacts=Counter(x[0] for x in explicit.values()),
                best=max(explicit.values(),default=None))


def scan(entries, projection):
    rows=[]
    histogram=Counter()
    pairs=Counter()
    contacts=Counter()
    scenes={}
    peaks=[]
    ns=projection["new"]
    for i,(t,lines,ws) in enumerate(entries):
        assert len(set(ws))==len(ws)
        g=ns[t][0]
        z=anchor(t,ws,g,scenes,i)
        rows.append([t,lines,len(ws),z["peak"],*z["unique"]])
        histogram.update(z["hist"])
        pairs.update(z["pairs"])
        contacts.update(z["contacts"])
        if z["best"]:
            peaks.append([i,*z["best"]])
        if i%300==0 or z["best"]:
            print("scanned",i,z["contacts"],flush=True)
    assert [a[0] for a in rows]==sorted(ns)
    total=[sum(row[i] for row in rows) for i in (-3,-2,-1)]
    assert sum(contacts.values())==total[2]
    assert sum(histogram.values())==600*len(rows)
    result=dict(squares=rows,distinct=sum(total),unique=total,
                mates=sum(a[2] for a in rows),max_mates=max(a[2] for a in rows),
                unrestricted=pairs,contacts=contacts,peaks=peaks,hist=histogram)
    return result,scenes


def frontier(key,keep=False):
    """Exact coverage by bank size, query choice and attempts after the reply."""
    n=len(key)
    # The unknown fixed row does not occur in the 2-cycles. Every other row,
    # including unused low replies, is available on the 5-cycle of an action.
    z=[sum((u>>i)&1 for u in key) for i in ID]
    assert z.count(0)>=1
    # All all-zero columns are interchangeable when counting replies.
    fixed=z.index(0)
    cols=[j for j in ID if j!=fixed]
    table={k:[(0,0,())]*(n+1) for k in range(1,n+1)}
    for b in range(1,n+1):
        for which in combinations(range(n),b):
            deg=[sum((key[j]>>c)&1 for j in which) for c in cols]
            for k in range(1,b+1):
                low=10*sum(min(k,d) for d in deg)
                high=8*sum(min(k,b-d) for d in deg)
                v=max(low,high)
                if v>table[k][b][0]:
                    table[k][b]=(v,1 if low>=high else 5,which)
    rows=[]
    for k,banks in table.items():
        assert banks[k][0]==40*k
        full=banks[-1][0]
        need=next(b for b in range(k,n+1) if banks[b][0]==full)
        lo=(full+39)//40
        assert need>=lo
        row=[k,full,min(n,k+1)*40,banks[min(n,k+1)][0],lo,need]
        if keep:
            row.append([[v,c,list(B)] for v,c,B in banks[k:]])
        rows.append(row)
    return rows


def stats(scenes):
    counts=Counter()
    premium=Counter()
    picks={}
    hist=Counter()
    for key,(mult,origin) in scenes.items():
        n=len(key)
        rows=frontier(key)
        counts["multiple"]+=mult
        hist[n]+=mult
        premium[max(r[5]-r[4] for r in rows)]+=mult
        labels=defaultdict(list)
        for k,R,direct,cached,lo,need in rows:
            for tag,margin in [
                ("strict",R-40*k), ("one_spare",R-cached),
                ("one_attempt",R-direct), ("both",R-max(cached,direct)),
                ("structural",need-lo), ("excess",need-k),
            ]:
                if margin>0:
                    labels[tag].append((margin,k))
        for tag,values in labels.items():
            counts[tag]+=mult
            delta,k=max(values)
            if tag not in picks or delta>picks[tag]["difference"]:
                picks[tag]=dict(origin=origin,key=list(key),difference=delta,k=k,
                                table=frontier(key,True))
    return dict(counts=counts,premium=premium,picks=picks,hist=hist)


def rebuild(q,r,c,query,reply,k):
    """Start with no cached action, only the pivot, corner and one observed row."""
    from combinatorics.transversal import transversals, bits
    assert reply!=r and query in (1,5)
    view={i for i in ID if i!=r}
    f=relative(q[10*r:10*r+10],q[c::10])
    arc=[0]*100
    patterns=0
    for four in combinations(sorted(view),4):
        if (reply in four)!=(query==1):
            continue
        hi=sorted(view-set(four))
        for other in four[1:]:
            a=four[0]
            b,e=sorted(set(four)-{a,other})
            for seq in permutations(hi[1:]):
                order=(hi[0],)+seq
                p=list(ID)
                p[a],p[other],p[b],p[e]=other,a,e,b
                for i,j in zip(order,order[1:]+order[:1]):
                    p[i]=j
                for i,j in enumerate(p):
                    arc[10*i+j]|=1<<patterns
                patterns+=1
    assert patterns==(4032 if query==1 else 5040)
    lines=list(transversals(q))
    labels=[]
    at=[0]*100
    for i,m in enumerate(lines):
        cells=list(bits(m))
        j=next(h//10 for h in cells if h%10==c)
        l=f.index(cells[r]%10)
        labels.append(arc[10*j+l])
        for point in cells:
            at[point]|=1<<i
    conflicts=[]
    for m in lines:
        x=0
        for point in bits(m):
            x|=at[point]
        conflicts.append(x)
    nodes=edges=0
    used=0
    results=[]
    stack=[]
    def visit(free,available,possible):
        nonlocal nodes,edges,used
        nodes+=1
        if not free:
            assert possible.bit_count()==1 and not (used&possible)
            used|=possible
            mate=[None]*100
            for j in stack:
                cells=list(bits(lines[j]))
                for h in cells:
                    mate[h]=cells[0]
            w=tuple(mate)
            assert score(w,q)==100
            p,=classify(f,[w],r,c)
            assert (reply in parts(p)[3])==(query==5)
            results.append(digits(w))
            return
        fewest=len(lines)+1
        for i in bits(free):
            feasible=available&at[i]
            if not feasible:
                return
            if feasible.bit_count()<fewest:
                take=feasible
                fewest=feasible.bit_count()
        for j in bits(take):
            edges+=1
            ok=possible&labels[j]&~used
            if not ok:
                continue
            stack.append(j)
            visit(free^lines[j],available&~conflicts[j],ok)
            stack.pop()
            if len(results)>=k:
                return
    visit((1<<100)-1,(1<<len(lines))-1,(1<<patterns)-1)
    return dict(lines=len(lines),patterns=patterns,nodes=nodes,edges=edges,mates=results)

def common(q,w):
    """Include exactly those matchings which are transversals of both endpoints."""
    cells=[(1<<int(a),1<<int(b)) for a,b in zip(q,w)]
    lines=[]
    def visit(i,cols,s,t,m):
        if i==100:
            lines.append(m)
            return
        free=cols
        while free:
            b=free&-free
            free-=b
            j=i+b.bit_length()-1
            u,v=cells[j]
            if s&u or t&v:
                continue
            visit(i+10,cols^b,s|u,t|v,m|1<<j)
    visit(0,1023,0,0,0)
    return lines


def caps(entries):
    from .value49 import packing,near,weighted
    counts=Counter()
    weights=Counter()
    exceptions=[]
    for i,(q,_,ws) in enumerate(entries):
        for j,w in enumerate(ws):
            lines=common(q,w)
            m=packing(lines)
            counts[f"{len(lines)},{m}"]+=1
            # Changing the symbol axis changes the meaning of a repeated value.
            # Transpose leaves it unchanged, so only three orientations matter.
            if m:
                for (r,c,t),(s,order) in zip(AXES,maps(tupled(q))):
                    if r>c:
                        continue
                    L=near(s,tuple(int(w[x]) for x in order))
                    assert sum(b==2 for _,b in L)==len(lines)
                    bound=weighted(L)
                    weights[bound]+=1
                    if bound>10:
                        exceptions.append([i,j,t,bound])
        if not i%500:
            print("common",i,flush=True)
    return dict(counts=counts,weights=weights,exceptions=exceptions)


def experiment(base,axes,r,c,k):
    """Materialize actions only after each reply. Cross-check against all free mates."""
    from combinatorics.transversal import analyze
    q=next(s for a,(s,_) in zip(AXES,maps(tupled(base))) if digits(a)==axes)
    query=1
    replies=[j for j in ID if j!=r]
    responses={j:rebuild(q,r,c,query,j,k) for j in replies}
    # Entire action catalogue is produced independently, after the nine replays.
    p,ws=analyze(q)
    f=relative(q[10*r:10*r+10],q[c::10])
    d=classify(f,ws,r,c)
    codes=sorted(d,key=lambda t:(masks([t]),t))
    key=masks(d)
    bank=frontier(key,True)
    _,full,_,_,_,need,options=bank[k-1]
    assert options[-1][1]==query
    retained=options[max(0,need-k-1)]
    action_set={}
    for z,item in responses.items():
        chosen=set()
        for w in map(tupled,item["mates"]):
            assert w in ws
            label,=classify(f,[w],r,c)
            assert label not in chosen
            chosen.add(label)
        expected=min(k,sum((m>>z)&1 for m in key))
        assert len(chosen)==expected
        action_set[z]=chosen
    x=relative(BORDERS[0],BORDERS[1])
    counts=Counter()
    slots=retained[2]
    for rest in permutations(replies):
        h=(r,)+rest
        wanted=[None]*10
        for i in ID:
            wanted[h[i]]=h[x[i]]
        a=tuple(wanted)
        if a not in d:
            continue
        counts["feasible"]+=1
        if a in action_set[h[query]]:
            counts["rebuilt"]+=1
        z=h[retained[1]]
        allowed=[codes[i] for i in slots if bool(key[i]>>z&1)==(retained[1]==1)]
        if a in allowed[:k]:
            counts["short"]+=1
    assert counts==dict(feasible=40*len(d),rebuilt=full,short=retained[0])
    return dict(pivot=digits(q),corner=[r,c],query=query,k=k,codes=list(map(digits,codes)),
                supports=list(key),bank=bank,counts=counts,replies=responses,
                unrestricted_nodes=sum(p["nodes"]),unrestricted_mates=len(ws),
                reply_nodes=sum(y["nodes"] for y in responses.values()))


def examples(scan_result,values):
    a=values["picks"]["both"]
    i,axes,r,c=a["origin"]
    q=scan_result["squares"][i][0]
    z=experiment(q,axes,r,c,a["k"])
    assert z["supports"]==a["key"]
    return dict(fresh=z,old=experiment(BASE[4]["pivot"],"012",0,5,4))



def all_caps(entries):
    cmd="""$ErrorActionPreference="Stop"
Add-Type -Path ([Console]::ReadLine()) -CompilerOptions '/optimize'
[Rebuild50]::Run()"""
    inputs=[(i,j,t,w) for i,(t,_,ws) in enumerate(entries) for j,w in enumerate(ws)]
    jobs=str(ROOT/"Rebuild50.cs")+"\n"+"".join(f"{t} {w}\n" for _,_,t,w in inputs)
    raw=subprocess.check_output(["pwsh","-NoProfile","-NonInteractive","-Command",cmd],
                                input=jobs,text=True)
    counts=Counter()
    weights=[Counter(),Counter()]
    witnesses={}
    for (i,j,t,w),line in zip(inputs,raw.splitlines(),strict=True):
        n,m,*vals=map(int,line.split())
        assert len(vals)==3
        counts[f"{n},{m}"]+=1
        weights[int(n>0)].update(vals)
        for axis,v in enumerate(vals):
            witnesses.setdefault(str(v),[i,j,axis])
    return dict(counts=counts,empty=weights[0],positive=weights[1],witnesses=witnesses)



def compose(z,a,b,c,e,u):
    assert c["counts"]==u["counts"] and c["weights"]==u["positive"]
    assert sum(u["empty"].values())==3*c["counts"]["0,0"]
    out=dict(projections=dict(touched=z["touched"],old=z["old"],sources=list(z["new"].values())),
             centers=a,actions=b,caps=u,examples=e)
    assert sum(c["counts"].values())==a["mates"]
    assert sum(c["weights"].values())==3*(a["mates"]-c["counts"]["0,0"])
    return json.loads(json.dumps(out))


def full():
    z=expand(covers(row["pivot"] for row in BASE))
    fresh=list(covers(z["new"]))
    a,sc=scan(fresh,z)
    b=stats(sc)
    c=caps(fresh)
    e=examples(a,b)
    return compose(z,a,b,c,e,all_caps(fresh))


def verify(out):
    """Independent bitset search for positive centers, then cold-start each query test."""
    from combinatorics.transversal import analyze
    a=out["centers"]
    assert sum(a["unique"])==a["distinct"]
    assert len(a["squares"])==len(out["projections"]["sources"])
    rebuilt=Counter()
    for i,score_,triple in a["peaks"]:
        t,lines,degree,peak,*counts=a["squares"][i]
        info,ma=analyze(tupled(t))
        assert (info["lines"],len(ma))==(lines,degree)
        g=out["projections"]["sources"][i][0]
        z=anchor(t,sorted(map(digits,ma)),g,{},i)
        assert z["peak"]==peak and z["unique"]==counts
        assert z["best"]==(score_,tuple(triple))
        rebuilt.update(z["contacts"])
    assert dict((str(k),v) for k,v in rebuilt.items())==a["contacts"]
    assert sum(rebuilt.values())==a["unique"][2]
    assert json.loads(json.dumps(examples(a,out["actions"])))==out["examples"]
    print("verified explicit centers",sum(rebuilt.values()),"and 18 response-specific searches")


def save(rec):
    path=ROOT/"rebuild50.json"
    if path.exists():
        assert rec==json.loads(path.read_bytes())
    else:
        path.write_bytes((json.dumps(rec,sort_keys=True,separators=(",",":"))+"\n").encode())


if __name__=="__main__":
    if sys.argv[1:]==["check"]:
        verify(json.loads((ROOT/"rebuild50.json").read_bytes()))
    else:
        save(full())
