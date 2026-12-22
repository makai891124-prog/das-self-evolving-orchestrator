"""Two exact-cover problems per pinned square, no additional square fixed."""
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BORDERS = ("0123456789", "0214367895", "0341275968")
R = range(10)
W = json.loads((ROOT / "border48.json").read_bytes())["witnesses"]
SEEDS = [(f"A{k}",0,row[0]) for k,row in sorted(W.items())] + [
    ("B",1,W["278"][1]),("C",2,W["278"][2])]
assert all(row[1:]==W["278"][1:] for row in W.values())


def swaps(q, restore):
    for a in range(3):
        # Two matchings of the remaining coordinates. Follow each alternating cycle.
        if a==0: lines=[q[i:i+10] for i in range(0,100,10)]
        if a==1: lines=[q[i::10] for i in R]
        if a==2: lines=[[q[i:i+10].index(str(j)) for i in range(0,100,10)] for j in R]
        for x,y in combinations(R,2):
            X,Y=lines[x],lines[y]; S=set(R); F=[]
            while S:
                i=S.pop(); C=[i];j=X.index(Y[i])
                while j!=i:
                    C.append(j);S.remove(j);j=X.index(Y[j])
                M=[(10*x+i,10*y+i) if a==0 else (10*i+x,10*i+y) if a==1 else (10*i+X[i],10*i+Y[i]) for i in C]
                if restore or all(min(u,v)>=10 and u%10 and v%10 for u,v in M):
                    F.append(M)
            for k in range(1,1<<len(F)):
                Q=list(q)
                for z,comp in enumerate(F):
                    if k>>z&1:
                        for i,j in comp: Q[i],Q[j]=Q[j],Q[i]
                w=''.join(Q)
                if restore:
                    Y=w.translate(str.maketrans(w[:10],BORDERS[0]))
                    cols=Y[::10]
                    order=[cols.index(x)*10 for x in q[::10]]
                    w=''.join(Y[i:i+10] for i in order)
                yield w


def layers(root, restore):
    singles=set(swaps(root,restore))-{root}
    doubles={w for q in singles for w in swaps(q,restore)}-singles-{root}
    return ({root},singles,doubles)


ENGINE = """
using System;
using System.Numerics;
using System.Collections.Generic;
using System.Threading.Tasks;
public class One48 {
    struct Line {
        public ulong l,h;
        public Line(ulong a,ulong b){l=a;h=b;}
    }
    string[] border={"0123456789","0214367895","0341275968"};
    int[] bit=new int[100];
    int[,] avail=new int[10,1024];
    List<Line>[] options=new List<Line>[10];
    Line[] path=new Line[10];
    List<string> mates=new List<string>();
    long nodes;
    int lines;
    public One48(){ for(int j=0;j<10;j++)options[j]=new List<Line>(); }
    void Gen(int s,int rows,int cols,int values,ulong l,ulong h){
        if(rows==0){
            options[s].Add(new Line(l,h)); lines++; return;
        }
        int r=BitOperations.TrailingZeroCount((uint)rows);
        int cands=cols & avail[r,values], next=rows&(rows-1);
        while(cands!=0){
            int i=10*r+BitOperations.TrailingZeroCount((uint)cands);
            int col=cands&-cands;
            Gen(s,next,cols^col,values^bit[i],i<64?l|(1UL<<i):l,i>=64?h|(1UL<<i):h);
            cands^=col;
        }
    }
    void Cover(int todo,ulong l,ulong h){
        nodes++;
        if(todo==0){
            char[] q=new char[100];
            for(int i=0;i<100;i++)for(int j=0;j<10;j++)
                if((((i<64?path[j].l:path[j].h)>>i)&1)!=0)q[i]=(char)('0'+j);
            mates.Add(new string(q));return;
        }
        int which=-1,best=int.MaxValue;
        for(int m=todo;m!=0;m&=m-1){
            int s=BitOperations.TrailingZeroCount((uint)m),n=0;
            foreach(Line b in options[s]){
                if((b.l&l)==0&&(b.h&h)==0&&++n>=best)break;
            }
            if(n==0)return;
            if(n<best){best=n;which=s;}
        }
        foreach(Line b in options[which]){
            if((b.l&l)==0&&(b.h&h)==0){
                path[which]=b;
                Cover(todo^(1<<which),l|b.l,h|b.h);
            }
        }
    }
    string Find(int t){
        mates.Clear();nodes=0;lines=0;
        for(int s=0;s<10;s++){
            options[s].Clear();
            int i=10*border[t].IndexOf((char)('0'+s));
            if(i!=0&&bit[s]==bit[i])continue;
            Gen(s,1022&~(1<<(i/10)),1022&~(1<<s),1023&~(bit[s]|bit[i]),
                    (1UL<<s)|(i<64?1UL<<i:0),i<64?0:1UL<<i);
        }
        Cover(1023,0,0);
        return lines+" "+nodes+" "+String.Join(",",mates);
    }
    string Solve(string input){
        for(int i=0;i<100;i++){
            int b=bit[i]=1<<(input[i+1]-'0');
            avail[i/10,b]=1<<(i%10);
        }
        for(int r=1;r<10;r++)for(int m=1;m<1024;m++){
            int sub=m&(m-1);
            if(sub!=0)avail[r,m]=avail[r,sub]|avail[r,m^sub];
        }
        string result="";
        for(int t=0;t<3;t++)if(t!=input[0]-'0')
            result+=(result==""?"":";")+Find(t);
        return result;
    }
    public static void Run(){
        string z;
        while((z=Console.ReadLine())!=null){
            int n=Int32.Parse(z);
            string[] q=new string[n];
            for(int i=0;i<n;i++)q[i]=Console.ReadLine();
            Parallel.For(0,n,new ParallelOptions{MaxDegreeOfParallelism=3},
               ()=>new One48(),(i,loop,a)=>{q[i]=a.Solve(q[i]);return a;},a=>{});
            Console.WriteLine(String.Join("\\n",q));Console.Out.Flush();
        }
    }
}
"""


def check(q,role):
    assert q[:10]==BORDERS[0] and q[::10]==BORDERS[role]
    assert all(len(set(q[10*r:10*r+10]))==len(set(q[r::10]))==10 for r in R)


def execute(request):
    cmd="Add-Type -TypeDefinition @'\n"+ENGINE+"\n'@ -CompilerOptions '/optimize'; [One48]::Run()"
    with subprocess.Popen(["pwsh","-NoProfile","-NonInteractive","-Command",cmd],
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        for i in range(0,len(request),4096):
            chunk=request[i:i+4096]
            p.stdin.write(str(len(chunk))+"\n"+"\n".join(str(t)+q for t,q in chunk)+"\n")
            p.stdin.flush()
            for role,q in chunk:
                data={}
                z=p.stdout.readline().rstrip("\r\n")
                for t,raw in zip([k for k in range(3) if k!=role],z.split(";"),strict=True):
                    n,m,ans=raw.split(" ")
                    mates=ans.split(",") if ans else []
                    for w in mates:
                        check(w,t)
                        assert len(set(zip(q,w)))==100
                    data[t]=(int(n),int(m),mates)
                yield (role,q),data
        p.stdin.close()
        assert p.wait()==0


def rerole(q,t):
    if q[::10]==BORDERS[t]:
        return q
    j=q[::10]
    return "".join(q[i:i+10] for u in BORDERS[t] for i in [10*j.index(u)])


def main():
    groups={}
    seeds=set()
    conventional=set()
    expanded=set()
    for label,role,q in SEEDS:
        check(q,role)
        for restore in (False,True):
            layers3=layers(q,restore)
            for depth,layer in enumerate(layers3):
                tag=f'{label}/{"restored" if restore else "direct"}/{depth}'
                groups[tag]={(role,w) for w in layer}
                (expanded if restore else conventional).update(groups[tag])
        print("layers",label,len(conventional),len(expanded),flush=True)
    assert conventional<=expanded
    groups["direct"]=conventional
    groups["restored"]=expanded
    for role,q in expanded:
        for t in range(3):
            seeds.add((t,rerole(q,t)))
    groups["reassigned"]=seeds
    queue=sorted(seeds)
    seen=set()
    adjacency={}
    counts={}
    n=0
    while queue:
        nxt=set()
        print("queue",len(queue),flush=True)
        for key,data in execute(queue):
            role,q=key
            seen.add(key)
            counts[key]=tuple((k,n1,n2,len(ws)) for k,(n1,n2,ws) in data.items())
            n+=1
            if n%50000==0:
                print("searched",n,len(adjacency),flush=True)
            nb={(k,w) for k,(_,_,ws) in data.items() for w in ws}
            if nb:
                adjacency[key]=nb
                nxt.update(nb)
                if len({t for t,w in nb})>1:
                    print("both",key,len(nb),flush=True)
                for u,v in combinations(sorted(nb),2):
                    if u[0]!=v[0] and len(set(zip(u[1],v[1])))==100:
                        print("WIN",sorted([u,key,v]),flush=True)
        queue=sorted(nxt-seen)
    groups["closure"]=seen
    for u,nb in adjacency.items():
        assert all(u in adjacency[v] for v in nb)
    print("done",len(seen),len(adjacency),flush=True)
    out=report(groups,counts,adjacency)
    out["independent"]=audit(out)
    path=ROOT/"one48.json"
    if path.exists():
        assert out==json.loads(path.read_bytes())
    else:
        path.write_bytes((json.dumps(out,indent=1,sort_keys=True)+"\n").encode())
    print(out["groups"]["closure"])


def report(groups,counts,adjacency):
    def profile(vertices):
        freq=Counter()
        nlines=nnodes=0
        for key in vertices:
            role,q=key
            a,b=counts[key]
            freq[str(role)+":"+str(a[3])+","+str(b[3])]+=1
            nlines+=a[1]+b[1]
            nnodes+=a[2]+b[2]
        return dict(squares=len(vertices),degrees=dict(freq),lines=nlines,nodes=nnodes)
    keys=sorted(adjacency)
    ids={u:i for i,u in enumerate(keys)}
    graph=[dict(role=u[0],square=u[1],neighbors=sorted(ids[w] for w in adjacency[u])) for u in keys]
    candidates=[]
    for i,v in enumerate(keys):
        for x,y in combinations(sorted(adjacency[v]),2):
            if x[0]!=y[0]:
                candidates.append([i,ids[x],ids[y],len(set(zip(x[1],y[1])))])
    return dict(groups={g:profile(z) for g,z in groups.items()},vertices=graph,
                  roots={label:[list(r) for r in counts[role,q]] for label,role,q in SEEDS},
                  wedges=candidates)



def reference(q,role):
    """Independent Python transversal enumeration and fixed-order packing."""
    cols=BORDERS[role]
    table=[]
    for s in BORDERS[0]:
        listed=[]
        def visit(row,used,which,mask):
            if row==10:
                listed.append(mask)
                return
            choices=[int(s)] if row==0 else [0] if cols[row]==s else range(1,10)
            for j in choices:
                i=10*row+j
                bit=1<<int(q[i])
                if used>>j&1 or which&bit:
                    continue
                visit(row+1,used|1<<j,which|bit,mask|1<<i)
        visit(0,0,0,0)
        table.append(listed)
    order=sorted(R,key=lambda s:len(table[s]))
    placements=[]
    mates=set()
    def pack(used):
        if len(placements)==10:
            mates.add(''.join(str(order[k]) for i in range(100)
                               for k,m in enumerate(placements) if m>>i&1))
            return
        for m in table[order[len(placements)]]:
            if not m&used:
                placements.append(m)
                pack(used|m)
                placements.pop()
    pack(0)
    return table,mates


def frontier(q,u,lines):
    """Best exact transversal count and number of cost-one residual completions."""
    order=sorted(R,key=lambda j:len(lines[j]))
    k=total=good=0
    remaining=[]
    def residual(used,j):
        if j==len(remaining):
            return 1
        s=remaining[j]
        def row(i,cols,vals,m):
            if i-vals.bit_count()>1:
                return 0
            if i==10:
                return residual(m,j+1) if vals.bit_count()==9 else 0
            opts=[s] if i==0 else [0] if int(BORDERS[u][i])==s else range(1,10)
            z=0
            for c in opts:
                idx=i*10+c
                if cols>>c&1 or m>>idx&1:
                    continue
                z+=row(i+1,cols|1<<c,vals|1<<int(q[idx]),m|1<<idx)
            return z
        return row(0,0,0,used)
    def visit(i,used,count,second):
        nonlocal k,total,good
        if count+10-i<k:
            return
        if i==10:
            if not second:
                k=max(k,count)
            else:
                total+=1
                good+=residual(used,0)
            return
        s=order[i]
        for line in lines[s]:
            if not line&used:
                visit(i+1,used|line,count+1,second)
        remaining.append(s)
        visit(i+1,used,count,second)
        remaining.pop()
    visit(0,0,0,False)
    visit(0,0,0,True)
    rows=[[k,total,good]]
    if k==8 and not good:
        k,total,good=7,0,0
        visit(0,0,0,True)
        rows.append([k,total,good])
    return rows


def audit(out):
    vertices=out["vertices"]
    graph={(v["role"],v["square"]):{(vertices[j]["role"],vertices[j]["square"])
           for j in v["neighbors"]} for v in vertices}
    assert len(graph)==len(vertices)
    roots={(t,q):name for name,t,q in SEEDS}
    bounds=Counter()
    packings={}
    for t,q in sorted(graph.keys()|roots.keys()):
        check(q,t)
        nb=graph.get((t,q),set())
        for u in sorted({0,1,2}-{t}):
            lines,actual=reference(q,u)
            assert actual=={w for v,w in nb if v==u}
            if (t,q) in roots:
                stats=out["roots"][roots[t,q]]
                assert [u,sum(map(len,lines)),len(actual)] in [[r,n,m] for r,n,_,m in stats]
                packings[roots[t,q]+"/"+"ABC"[u]]=frontier(q,u,lines)
            # If q and w are already orthogonal, only a common transversal
            # of both can yield zero deficit in a symbol class of role u.
            for v,w in sorted(nb):
                if t<v and v!=u:
                    good=[[m for m in lst if len({x for i,x in enumerate(w) if m>>i&1})==10]
                          for lst in lines]
                    def best(k,taken):
                        if k==10:return 0
                        return max([best(k+1,taken)]+[1+best(k+1,taken|m)
                                           for m in good[k] if not m&taken])
                    bounds[290+best(0,0)]+=1
    assert sum(bounds.values())*2==sum(map(len,graph.values()))
    sizes=Counter()
    unvisited=set(graph)
    while unvisited:
        nodes={unvisited.pop()}
        stack=list(nodes)
        while stack:
            for v in graph[stack.pop()]-nodes:
                nodes.add(v)
                unvisited.remove(v)
                stack.append(v)
        sizes[len(nodes)]+=1
    print("Independent audit",len(roots.keys()|graph.keys()),"vertices",
          "components",dict(sorted(sizes.items())),"edge caps",dict(sorted(bounds.items())))
    return dict(packings=packings,components={str(k):n for k,n in sizes.items()},
                caps={str(k):n for k,n in bounds.items()})


if __name__ == "__main__":
    if sys.argv[1:]==["check"]:
        rec=json.loads((ROOT/"one48.json").read_bytes())
        assert audit(rec)==rec["independent"]
    else:
        main()
