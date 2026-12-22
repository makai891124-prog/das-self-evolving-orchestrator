"""Exact frontier above a score floor for the 16,446 free projections of v50."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import json
import subprocess
import sys

from incidence.corners import ID, BORDERS, inverse, relative, parts, line, joint, fit_order
from .rebuild50 import covers, score, digits
from .value49 import near
from .packing import near as residual

ROOT = Path(__file__).resolve().parent
TMP = ROOT.parent / "state/audit/remote51/escape"
RECORD = ROOT / "escape51.json"
SQUARES = json.loads((ROOT / "rebuild50.json").read_bytes())["centers"]["squares"]
ALL = (1 << 100)-1
FLOOR = 280
FOCUS = [(1145,0,2),(1199,2,2),(2039,0,0),(2372,15,2)]


def orient(q,w,axis):
    # Same convention as Rebuild50.cs. Transposition adds no new partitions.
    s,a=[None]*100,[None]*100
    for i,(v,u) in enumerate(zip(q,w)):
        r,c=divmod(i,10)
        z=int(v)
        j=(10*c+z,10*r+z,10*r+c)[axis]
        s[j]=(r,c,z)[axis]
        a[j]=int(u)
    return tuple(s),tuple(a)


def latin(q):
    return len(q)==100 and all(set(row)==set(ID) for i in ID
        for row in (q[10*i:10*i+10],q[i::10]))


def legal(q,w,x):
    """Find a common relabeling. All three target columns must fit at once."""
    for r,c in product(ID,repeat=2):
        f,g,h=[line(s,r,c) for s in (q,w,x)]
        if not parts(relative(f,g)) or not parts(relative(f,h)):
            continue
        for flip in (False,True):
            a,b,d=map(inverse,(f,g,h)) if flip else (f,g,h)
            for roles in permutations(range(3)):
                t,u,v=(BORDERS[i] for i in roles)
                z=next(joint(relative(a,b),relative(a,d),relative(t,u),relative(t,v)),None)
                if z is not None:
                    return [digits(i) for i in fit_order((q,w,x),(r,c),roles,flip,z)]
    return None




def repair(q,w,x):
    """All common relabelings placing q and w, followed by forced row repair of x."""
    seen=set()
    best={}
    matches=0
    rolesets=[]
    for role in permutations(range(3)):
        t,u,v=(BORDERS[i] for i in role)
        rolesets.append((role,relative(t,u),relative(t,v)))
    for flip in (False,True):
        def turn(s):
            return tuple(s[j*10+i] for i in ID for j in ID) if flip else s
        a,b,d=map(turn,(q,w,x))
        for r,c in product(ID,repeat=2):
            f=line(a,r,c)
            left=relative(f,line(b,r,c))
            if not parts(left):
                continue
            inv_right=inverse(relative(f,line(d,r,c)))
            for role,u,v in rolesets:
                for h in joint(left,left,u,u):
                    matches+=1
                    # At the original row h[i], use row inv_right[h[v[i]]] of d.
                    rho=list(ID)
                    for i in ID:
                        rho[h[i]]=inv_right[h[v[i]]]
                    rho=tuple(rho)
                    if (flip,rho) in seen:
                        continue
                    seen.add((flip,rho))
                    changed=sum(j!=i for i,j in enumerate(rho))
                    p=tuple(d[10*i+j] for i in rho for j in ID)
                    total=100+score(a,p)+score(b,p)
                    if changed not in best or best[changed][0]<total:
                        best[changed]=(total,role,r,c,flip,h,p)
    def make(k):
        total,role,r,c,flip,h,p=best[k]
        def turn(s):
            return tuple(s[j*10+i] for i in ID for j in ID) if flip else s
        return [digits(t) for t in fit_order([turn(q),turn(w),p],(r,c),role,False,h)]
    if not best:
        return dict(alignments=0)
    first=min(best)
    peak=max(best,key=lambda k:(best[k][0],-k))
    return dict(alignments=matches,moves=len(seen),minimum=first,peak_change=peak,
                value=best[peak][0],near_value=best[first][0],witness=make(peak))



def masks(x):
    return [sum(1<<i for i,y in enumerate(x) if y==j) for j in ID]


def packs(lines, pos=0, used=0, chosen=()):
    yield chosen
    for j in range(pos,len(lines)):
        m=lines[j][0]
        if not m&used:
            yield from packs(lines,j+1,used|m,chosen+(m,))


def analyze_case(i,j,k,w,solutions):
    q=SQUARES[i][0]
    a,b=orient(q,w,k)
    assert latin(a) and latin(b) and score(a,b)==100
    L=near(a,b)
    weights=dict(L)
    perfect={m for m,v in L if v==2}
    options=list(packs(L))
    gain=lambda z: sum(weights.get(m,0) for m in z)
    immediate=max(map(gain,options))
    max_commons=max(len(perfect.intersection(z)) for z in options)
    greedy=[set(z) for z in options if gain(z)==immediate]
    terminal=[]
    for digits_x in solutions:
        x=tuple(map(int,digits_x))
        assert latin(x) and x[:10]==ID
        values=[score(a,x),score(b,x)]
        tot=100+sum(values)
        xs=set(masks(x))
        reward=gain(xs)
        assert tot>=FLOOR and tot<=280+reward
        fixed=repair(a,b,x)
        border=legal(a,b,x)
        assert (border is not None)==(fixed.get("minimum")==0)
        terminal.append(dict(value=tot,pairs=values,gain=reward,repair=fixed,
            debt=280+reward-tot,commons=len(perfect&xs),x=digits_x,border=border))
    opt=max(t["value"] for t in terminal)
    winners=[t for t in terminal if t["value"]==opt]
    ends=[set(masks(tuple(map(int,t["x"])))) for t in winners]
    loss=[min(len(g-z) for z in ends) for g in greedy]
    retain=[m for m in perfect if any(m in z for z in ends)]
    return dict(case=[i,j,k],mate=w,best=opt,max_early=immediate,max_common=max_commons,
        common_lines=len(perfect),retained=len(retain),greedy_count=len(greedy),
        greedy_kept=loss.count(0),min_drop=min(loss),max_drop=max(loss),
        gain_gap=immediate-max(t["gain"] for t in winners),
        common_gap=max_commons-max(t["commons"] for t in winners),
        terminals=terminal)


def counter_text(c):
    return {str(k):v for k,v in sorted(c.items())}


def aggregate(hits):
    spectrum=Counter()
    centers=Counter()
    borders=Counter()
    retention=Counter()
    perfect=Counter()
    loss=Counter()
    single=Counter()
    for row in hits:
        centers[row["best"]]+=1
        for t in row["terminals"]:
            spectrum[t["value"]]+=1
            if t["border"]:
                borders[t["value"]]+=1
        loss[row["min_drop"]]+=1
        single[row["gain_gap"]]+=1
        label="none" if row["min_drop"] else "some" if row["max_drop"] else "all"
        retention[label]+=1
        if row["common_lines"]:
            winner=[t for t in row["terminals"] if t["value"]==row["best"]]
            label="forbidden" if not row["retained"] else \
                  "required" if min(t["commons"] for t in winner) else "optional"
            perfect[label]+=1
    return dict(scores=counter_text(spectrum),best=counter_text(centers),
                borders=counter_text(borders),greedy=retention,perfect=perfect,
                revoke=counter_text(loss),gain_gap=counter_text(single))


def collect(inputs,rows):
    nodes=[0]*3
    bound=Counter()
    hits=[]
    digest=sha256()
    count=0
    for key,text in zip(inputs,rows,strict=True):
        i,j,k,q,w=key
        pieces=text.split()
        head=list(map(int,pieces[:12]))
        assert head[:3]==[i,j,k] and q==SQUARES[i][0]
        for t in range(3):
            nodes[t]+=head[7+t]
        count+=1
        bound[head[6]]+=1
        digest.update((" ".join(pieces)+"\n").encode())
        if not head[10]:
            assert len(pieces)==12 and not head[11]
            continue
        solutions=[t.split(":")[1] for t in pieces[12:]]
        assert len(set(solutions))==len(solutions)==head[10]
        data=analyze_case(i,j,k,w,solutions)
        assert (data["max_common"],data["max_early"],data["best"])==(head[5],head[6],head[11])
        for token,t in zip(pieces[12:],data["terminals"]):
            code=int(token.split(":")[0])
            assert code==(t["value"]-200)*10000+t["commons"]*100+t["gain"]
        hits.append(data)
    assert count==16446 and len(SQUARES)==2383
    return dict(floor=FLOOR,conditions=count,trace=digest.hexdigest(),nodes=nodes,
                local=counter_text(bound),result=aggregate(hits),hits=hits)


def enumerate_pairs():
    for i,(q,n,ws) in enumerate(covers(row[0] for row in SQUARES)):
        assert SQUARES[i][:3]==[q,n,len(ws)]
        for j,w in enumerate(ws):
            for k in range(3):
                yield i,j,k,q,w



def locked(hits):
    selected=[a for a in hits if tuple(a["case"]) in FOCUS]
    data=[]
    for item in selected:
        i,j,k=item["case"]
        data.append(f"{i} {j} {k} {SQUARES[i][0]} {item['mate']} {item['max_early']}")
    cmd="""$ErrorActionPreference='Stop'
Add-Type -Path ([Console]::ReadLine()) -CompilerOptions '/optimize'
[Escape51]::Lock()"""
    trace=subprocess.check_output(["pwsh","-NoProfile","-NonInteractive","-Command",cmd],
        input="\n".join([str(ROOT/"Escape51.cs")]+data)+"\n",text=True)
    answers=[]
    for item,L in zip(selected,trace.splitlines(),strict=True):
        i,j,k=item["case"]
        cells=L.split()
        best=int(cells[11])
        assert [i,j,k]==list(map(int,cells[:3]))
        a,b=orient(SQUARES[i][0],item["mate"],k)
        W=dict(near(a,b))
        for y in cells[12:]:
            x=tuple(map(int,y.split(":")[1]))
            assert latin(x) and score(a,x)+score(b,x)+100==best
            assert sum(W.get(m,0) for m in masks(x))==item["max_early"]
        answers.append(dict(case=item["case"],value=best,ways=int(cells[10]),
                            witness=cells[12].split(":")[1]))
    return answers


def run():
    TMP.mkdir(parents=True,exist_ok=True)
    pairs=list(enumerate_pairs())
    source=TMP/"pairs.txt"
    output=TMP/"full.txt"
    source.write_text("".join(" ".join(map(str,r))+"\n" for r in pairs),encoding="ascii")
    cmd="""$ErrorActionPreference='Stop'
Add-Type -Path ([Console]::ReadLine()) -CompilerOptions '/optimize'
[Escape51]::Run([Console]::ReadLine(),[Console]::ReadLine(),280,0,16446)
"""
    subprocess.run(["pwsh","-NoProfile","-NonInteractive","-Command",cmd],
        input="\n".join(map(str,[ROOT/"Escape51.cs",source,output]))+"\n",text=True,check=True)
    rec=collect(pairs,output.read_text(encoding="ascii").splitlines())
    rec["locked"]=locked(rec["hits"])
    return rec


def independent(q,w,minimum,require=0):
    """Reverse row order for costs 0..2. Pack by integer conflict bitsets."""
    lines={}
    def visit(r,cols,seen,other,expense,m):
        if r<0:
            lines[m]=expense
            return
        for c in ID:
            if cols>>c&1:
                continue
            j=10*r+c
            u,v=1<<q[j],1<<w[j]
            e=expense+bool(u&seen)+bool(v&other)
            if e<=2:
                visit(r-1,cols|1<<c,seen|u,other|v,e,m|1<<j)
    visit(9,0,0,0,0,0)
    positive=[(m,2-d) for m,d in lines.items() if d<2]
    flat=[m for m,d in lines.items() if d==2]
    bycell=[0]*100
    def indices(mask):
        while mask:
            b=mask&-mask
            yield b.bit_length()-1
            mask-=b
    for j,m in enumerate(flat):
        for i in indices(m):
            bycell[i]|=1<<j
    def remaining(mask):
        valid=(1<<len(flat))-1
        for i in indices(mask):
            valid&=~bycell[i]
        return valid
    after=[remaining(m)&~((2<<j)-1) for j,m in enumerate(flat)]
    found=set()
    def tail(ls,free,budget,low,last):
        if not free:
            assert len(ls)==10
            board=[None]*100
            for line_mask in ls:
                label=(line_mask&-line_mask).bit_length()-1
                for i in indices(line_mask):
                    board[i]=label
            x=digits(board)
            assert x not in found
            found.add(x)
            return
        for cost,m in residual(q,w,free,low,budget//(10-len(ls)),last):
            tail(ls+(m,),free^m,budget-cost,cost,m)
    def add(ls,free,candidates,room):
        n=10-len(ls)
        if room>=n:
            tail(ls,free,2*n+room,3,0)
        if n-room<=candidates.bit_count():
            for j in indices(candidates):
                add(ls+(flat[j],),free^flat[j],candidates&after[j],room)
    for p in packs(positive):
        gain=sum(2-lines[m] for m in p)
        if gain<require:
            continue
        room=280-minimum+gain
        if room>=0:
            add(p,ALL^sum(p),remaining(sum(p)),room)
    return found


def verify(record):
    assert record["floor"]==FLOOR and record["conditions"]==16446
    assert sum(record["local"].values())==16446
    rebuilt=[]
    tests=[]
    for item in record["hits"]:
        i,j,k=item["case"]
        w=item["mate"]
        solutions=[t["x"] for t in item["terminals"]]
        assert len(solutions)==len(set(solutions))
        rec=analyze_case(i,j,k,w,solutions)
        assert rec==item
        rebuilt.append(rec)
        if (i,j,k) in FOCUS:
            a,b=orient(SQUARES[i][0],w,k)
            best=item["best"]
            expected={t["x"] for t in item["terminals"] if t["value"]==best}
            assert independent(a,b,best)==expected
            fixed=next(k for k in record["locked"] if k["case"]==item["case"])
            locked_set=independent(a,b,fixed["value"],item["max_early"])
            assert len(locked_set)==fixed["ways"] and fixed["witness"] in locked_set
            assert all(100+score(a,x)+score(b,x)==fixed["value"]
                       for x in (tuple(map(int,t)) for t in locked_set))
            tests.append([i,j,k,best,len(expected)])
    assert len(tests)==len(FOCUS)
    assert aggregate(rebuilt)==record["result"]
    print("Independent threshold checks",tests,flush=True)


def save(rec):
    print(rec["result"],flush=True)
    if RECORD.exists():
        assert rec==json.loads(RECORD.read_bytes())
    else:
        RECORD.write_bytes((json.dumps(rec,sort_keys=True,indent=1)+"\n").encode())


if __name__=="__main__":
    if sys.argv[1:]==["check"]:
        verify(json.loads(RECORD.read_bytes()))
    else:
        save(run())
