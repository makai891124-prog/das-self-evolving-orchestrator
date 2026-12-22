using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;
using System.Numerics;

// All listed branches exchange values between complete rows, at fixed columns.
// Nothing fixes a particular orthogonal edge or a particular output square.
public sealed class Jump49 {
 static int PC(int x) => BitOperations.PopCount((uint)x);
 static int At(int x) => BitOperations.TrailingZeroCount((uint)x);
 struct Row {
   public ulong lo, hi;
   public int changes;
   public byte[] values;
 }
 static void Fill(byte[] grid, int set, int self, int left, int col, int budget,
                   Row item, List<Row> answer) {
   if (col == 10) {
     if (item.changes>=2) {
       item.values=(byte[])item.values.Clone();
       answer.Add(item);
     }
     return;
   }
   for (int rows=set;rows!=0;rows&=rows-1) {
     int x=At(rows);
     if (x!=self && item.changes==budget) continue;
     byte v=grid[10*x+col];
     if ((left & (1<<v))==0) continue;
     var trial=item;
     if (x!=self) ++trial.changes;
     int pos=10*col+v;
     if (pos<64) trial.lo|=1UL<<pos;
     else trial.hi|=1UL<<(pos-64);
     trial.values[col]=v;
     Fill(grid,set,self,left^(1<<v),col+1,budget,trial,answer);
   }
 }
 static void Pack(byte[] candidate, int[] rows, Row[][] variants, int at,
                  int allowance, ulong lo, ulong hi, List<byte[]> output) {
   if (at==rows.Length) {
     output.Add((byte[])candidate.Clone());
     return;
   }
   foreach (var change in variants[at]) {
     if (change.changes > allowance - 2*(rows.Length-at-1)) break;
     if (((lo & change.lo)|(hi & change.hi))!=0) continue;
     Array.Copy(change.values,0,candidate,10*rows[at],10);
     Pack(candidate,rows,variants,at+1,allowance-change.changes,lo|change.lo,hi|change.hi,output);
   }
 }
 static List<byte[]> Pool(byte[] grid, int radius) {
   var result=new List<byte[]>(){grid};
   for (int set=0;set<1024;set++) {
     int n=PC(set);
     if (n<2||2*n>radius) continue;
     var labels=Enumerable.Range(0,10).Where(x=>(set>>x&1)==1).ToArray();
     Row[][] moves=new Row[n][];
     for (int i=0;i<n;i++) {
       var lines=new List<Row>();
       Fill(grid,set,labels[i],1023,0,radius-2*(n-1),new Row(){values=new byte[10]},lines);
       moves[i]=lines.OrderBy(y=>y.changes).ToArray();
     }
     Pack((byte[])grid.Clone(),labels,moves,0,radius,0,0,result);
   }
   return result;
 }
 static ulong Match(byte[] g,int r,int c) {
   Span<byte> inv=stackalloc byte[10];
   for (int x=0;x<10;x++) inv[g[10*r+x]]=(byte)x;
   ulong word=0;
   for (int x=0;x<10;x++) word|=(ulong)inv[g[10*x+c]]<<(4*x);
   return word;
 }

 static int Get(ulong p,int i) => (int)(p>>(4*i))&15;
 static ulong Inverse(ulong p) {
   ulong q=0;
   for(int i=0;i<10;i++) q|=(ulong)i<<(Get(p,i)*4);
   return q;
 }
 static ulong Compose(ulong p,ulong q) {
   ulong result=0;
   for(int i=0;i<10;i++) result|=(ulong)Get(p,Get(q,i))<<(4*i);
   return result;
 }
 // The origin r is fixed. In addition there must be exactly four
 // points on 2-cycles. The other five have to form a 5-cycle.
 static int Support(ulong p,int r) {
   int two=0;
   for(int x=0;x<10;x++) if(x!=r) {
     int y=Get(p,x);
     if(y==x) return 0;
     if(Get(p,y)==x) two|=1<<x;
   }
   return PC(two)==4 ? two : 0;
 }
 // Construct the common row reindexing. The column reindexing is then forced.
 static readonly int[] T1={0,2,1,4,3,6,7,8,9,5},T2={0,3,4,1,2,7,5,9,6,8};
 static ulong Align(ulong p,ulong q,int r,int two) {
   int x=At(two),y=Get(p,x),z=Get(q,x);
   if(y==z||Get(q,y)!=Get(p,z)) return 0;
   Span<int> row=stackalloc int[10];
   row[0]=r; row[1]=x; row[2]=y; row[3]=z; row[4]=Get(p,z);
   for(int f=1023^two^(1<<r); f!=0; f&=f-1) {
     row[5]=At(f);
     for(int i=6;i<=9;i++) row[i]=Get(p,row[i-1]);
     int j=0;
     while(j<10&&row[T1[j]]==Get(p,row[j])&&row[T2[j]]==Get(q,row[j])) j++;
     if(j==10) {
       ulong h=0;
       for(int i=0;i<10;i++) h|=(ulong)row[i]<<(4*i);
       return h;
     }
   }
   return 0;
 }
 static int Defect(byte[] x,byte[] y) {
   ulong lo=0,hi=0;
   for(int i=0;i<100;i++) {
     int bit=x[i]*10+y[i];
     if(bit<64) lo|=1UL<<bit; else hi|=1UL<<(bit-64);
   }
   return 100-BitOperations.PopCount(lo)-BitOperations.PopCount(hi);
 }
 static string Project(byte[] x, ulong rows, ulong cols) {
   var s=new char[100];
   Span<int> inv=stackalloc int[10];
   for(int i=0;i<10;i++) inv[x[10*Get(rows,0)+Get(cols,i)]]=i;
   for(int i=0;i<100;i++) s[i]=(char)('0'+inv[x[10*Get(rows,i/10)+Get(cols,i%10)]]);
   return new string(s);
 }
 sealed class Bundle {
   public ulong word;
   public List<int> list=new List<int>();
 }
 static Bundle[] Group(List<byte[]> pool,int row,int col) {
   var groups=new Dictionary<ulong,Bundle>();
   for(int i=0;i<pool.Count;i++) {
     var k=Match(pool[i],row,col);
     if(!groups.TryGetValue(k,out var v)) groups[k]=v=new Bundle{word=k};
     v.list.Add(i);
   }
   return groups.Values.ToArray();
 }
 sealed class Record {
   public string tag;
   public int best=301,worst=101;
   public long ties;
   public bool balanced;
 }
 readonly Record[] records={new Record{tag="total"},new Record{tag="broken"},new Record{tag="floor",balanced=true}};
 struct Change {
   public ulong c,d,x,y,a,b;
 }
 Change[,][] plans=new Change[3,3][];
 void Setup(){
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j) {
     int[] seen=new int[100];
     var U=pools[i][0]; var V=pools[j][0];
     for(int p=0;p<100;p++) ++seen[10*U[p]+V[p]];
     var range=plans[i,j]=new Change[pools[i].Count];
     for(int s=0;s<range.Length;s++){
       var X=pools[i][s];
       Change q=default;
       for(int p=0;p<100;p++) if(X[p]!=U[p]){
         if(p<64) q.c|=1UL<<p; else q.d|=1UL<<(p-64);
         int orig=10*U[p]+V[p];
         if(seen[orig]==1) {
           int m=i<j ? orig : 10*V[p]+U[p];
           if(m<64) q.x|=1UL<<m; else q.y|=1UL<<(m-64);
         }
         int n=i<j ? 10*X[p]+V[p] : 10*V[p]+X[p];
         if(n<64) q.a|=1UL<<n; else q.b|=1UL<<(n-64);
       }
       // Include initially missing pairs in the missing mask.
       for(int n=0;n<100;n++) if(seen[n]==0) {
          int m=i<j ? n : n%10*10+n/10;
          if(m<64) q.x|=1UL<<m; else q.y|=1UL<<(m-64);
       }
       range[s]=q;
     }
   }
 }
 // Originally absent and singly covered pairs lost to edits form a necessary
 // deficit. Independent edits can restore their own targets. Each simultaneous
 // edit may restore at most one additional target.
 static int Lower(in Change p,in Change q) {
   return BitOperations.PopCount((p.x|q.x)&~(p.a|q.a))+
          BitOperations.PopCount((p.y|q.y)&~(p.b|q.b))-
          BitOperations.PopCount(p.c&q.c)-BitOperations.PopCount(p.d&q.d);
 }
 int origin;
 long valid,branches,checkedPairs;
 List<byte[]>[] pools;
 string name;
 void Save(Record rank,int total,int worst,int u,int v,int w,int i,int j,int k,ulong rows) {
   if(rank.balanced) {
     if(worst>rank.worst || (worst==rank.worst && total>rank.best))return;
   } else if(total>rank.best) return;
   if(total==rank.best && (!rank.balanced || worst==rank.worst)){++rank.ties;return;}
   rank.best=total;
   rank.worst=worst;
   rank.ties=1;
   var ids=new int[3];ids[u]=i;ids[v]=j;ids[w]=k;
   var result=Enumerable.Range(0,3).Select(t=>pools[t][ids[t]]).ToArray();
   ulong cols=Compose(Match(result[0],origin/10,origin%10),rows);
   var raw=result.Select(g=>String.Concat(g));
   var outLines=result.Select(g=>Project(g,rows,cols));
   string data=String.Join(" ",new[]{origin}.Concat(ids))+" "+String.Join(" ",outLines)+" "+String.Join(" ",raw)+" "+rows+" "+cols;
   Console.WriteLine(rank.tag+" "+(300-total)+" "+(100-worst)+" at "+origin);
   File.WriteAllText(name+"-"+rank.tag+".txt",data+"\n");
 }
 // A nonnegative deficit lets us drop a partial sum once it loses each objective.
 void Evaluate(Bundle a,Bundle b,Bundle c,ulong rows) {
   branches++;
   valid+=(long)a.list.Count*b.list.Count*c.list.Count;
   int u=0,v=1,w=2;
   if (a.list.Count>c.list.Count) {(a,c)=(c,a);(u,w)=(w,u);}
   if (b.list.Count>c.list.Count) {(b,c)=(c,b);(v,w)=(w,v);}
   foreach(int i in a.list) foreach(int j in b.list) {
     var x=pools[u][i];var y=pools[v][j];
     int xy=Defect(x,y);
     checkedPairs++;
     if (xy>records[0].best && xy>records[1].best && xy>records[2].worst) continue;
     ref var t=ref plans[u,w][i]; ref var s=ref plans[v,w][j];
     var du=plans[w,u];var dv=plans[w,v];
     int totalCut=Math.Max(records[0].best,records[1].best)-xy;
     int weak=records[2].worst;
     foreach(int k in c.list) {
       int m=Lower(t,du[k]),n=Lower(s,dv[k]);
       if(m+n>totalCut && (xy>weak||m>weak||n>weak))continue;
       var z=pools[w][k];
       int xz=Defect(x,z);
       int partial=xy+xz, high=Math.Max(xy,xz);
       if (partial>records[0].best && partial>records[1].best && high>records[2].worst) continue;
       int yz=Defect(y,z);
       int total=partial+yz, worst=Math.Max(high,yz);
       if(total<=records[0].best) Save(records[0],total,worst,u,v,w,i,j,k,rows);
       if(i>0&&j>0&&k>0&&xy>0&&xz>0&&yz>0) {
         if(total<=records[1].best) Save(records[1],total,worst,u,v,w,i,j,k,rows);
         if(worst<=records[2].worst) Save(records[2],total,worst,u,v,w,i,j,k,rows);
       }
     }
   }
 }
 void Origin(int pos) {
   origin=pos;
   int r=pos/10,c=pos%10;
   var X=Group(pools[0],r,c);
   var Y=Group(pools[1],r,c);
   var Z=Group(pools[2],r,c);
   var lists=new List<(Bundle b,ulong p)>[1024];
   foreach (var a in X) {
     ulong f=Inverse(a.word);
     foreach(var b in Y) {
       ulong p=Compose(f,b.word);
       int two=Support(p,r);
       if(two!=0) (lists[two]??=new List<(Bundle,ulong)>()).Add((b,p));
     }
     foreach(var d in Z) {
       ulong q=Compose(f,d.word);
       int two=Support(q,r);
       if(two==0||lists[two]==null) continue;
       foreach(var t in lists[two]) {
         ulong h=Align(t.p,q,r,two);
         if(h!=0) Evaluate(a,t.b,d,h);
       }
     }
     foreach(var l in lists) l?.Clear();
   }
 }
 public static void Run(string[] digits,int[] cap,string dest,int limit) {
   if(digits.Length!=3||digits.Any(s=>s.Length!=100)||cap.Length!=3||cap.Any(v=>v<0||v>14)||limit<1||limit>100)
     throw new ArgumentException("three order-ten grids and three radii, 1..100 origins");
   var o=new Jump49{name=dest};
   o.pools=digits.Select((s,i)=>Pool(s.Select(z=>(byte)(z-'0')).ToArray(),cap[i])).ToArray();
   Console.WriteLine("groups "+String.Join(" ",o.pools.Select(x=>x.Count)));
   o.Setup();
   for(int t=0;t<limit;t++) {
     o.Origin(t);
     if((t+1)%10==0)
       Console.WriteLine("step "+(t+1)+" "+(300-o.records[0].best)+" "+o.branches+" "+o.valid);
   }
   string line=String.Join(" ",new long[]{limit,o.branches,o.valid,o.checkedPairs})+" "+
       String.Join(" ",o.records.Select(r=>r.tag+"/"+(300-r.best)+"/"+(100-r.worst)+"/"+r.ties));
   Console.WriteLine("done "+line);
   File.WriteAllText(dest+".txt",line+"\n");
 }
}

// Exact additional test, fixing two outputs and allowing any Latin third output
// whose two projections both miss at most the requested number of pairs.
public sealed class OneMore49 {
 struct Line {
   public ulong lo,hi;
   public int x,y;
   public Line Add(int i) {
      var n=this;
      if (i<64) n.lo|=1UL<<i; else n.hi|=1UL<<(i-64);
      return n;
   }
   public bool Disjoint(ulong a,ulong b)=>((lo&a)|(hi&b))==0;
 }
 int[] g,x,y,order;
 Line[][] candidates=new Line[10][];
 Line[] choice=new Line[10];
 long nodes;
 void Generate(int label,int c,int left,int a,int b,Line p,List<Line> outp){
   if(c==10){
     p.x=10-BitOperations.PopCount((uint)a);p.y=10-BitOperations.PopCount((uint)b);
     outp.Add(p);return;
   }
   int options=c==0 ? left & (1<<Enumerable.Range(0,10).First(r=>g[10*r]==label))
                    : c==label ? left&1 : left&1022;
   while(options!=0){
     int bit=options&-options;options-=bit;
     int i=10*BitOperations.TrailingZeroCount((uint)bit)+c;
     Generate(label,c+1,left^bit,a|(1<<x[i]),b|(1<<y[i]),p.Add(i),outp);
   }
 }
 bool Try(int k,int a,int b,ulong lo,ulong hi) {
    if(++nodes>100000000) throw new Exception("node cap");
    if(k==10)return true;
    int reserve=0;
    for(int j=9;j>k;j--){
      bool ok=false;
      foreach(var q in candidates[j]){
        if(q.x+q.y+reserve>a+b)return false;
        if(q.x<=a&&q.y<=b&&q.Disjoint(lo,hi)){
           reserve+=q.x+q.y;ok=true;break;
        }
      }
      if(!ok)return false;
    }
    foreach(var q in candidates[k]){
       if(q.x+q.y+reserve>a+b)break;
       if(q.x>a||q.y>b||!q.Disjoint(lo,hi))continue;
       choice[k]=q;
       if(Try(k+1,a-q.x,b-q.y,lo|q.lo,hi|q.hi))return true;
    }
    return false;
 }
 public static void Run(string[] input,int axis,int allowed){
    int[][] data=input.Select(t=>t.Select(z=>z-'0').ToArray()).ToArray();
    var m=new OneMore49{g=data[axis],x=data[(axis+1)%3],y=data[(axis+2)%3]};
    int baseCount=Enumerable.Range(0,100).Select(i=>10*m.x[i]+m.y[i]).Distinct().Count();
    if(baseCount<100-allowed){Console.WriteLine("fixed "+axis+" "+baseCount);return;}
    var rows=new Line[10][];
    for(int s=0;s<10;s++){
      var variants=new List<Line>();
      m.Generate(s,0,1023,0,0,new Line(),variants);
      rows[s]=variants.OrderBy(q=>q.x+q.y).ToArray();
    }
    m.order=Enumerable.Range(0,10).OrderBy(i=>rows[i].Count(q=>q.x+q.y<=rows[i][0].x+rows[i][0].y+1)).ToArray();
    m.candidates=m.order.Select(k=>rows[k]).ToArray();
    bool ok=m.Try(0,allowed,allowed,0,0);
    if(ok){
      for(int i=0;i<100;i++)
        for(int s=0;s<10;s++)
           if(!m.choice[s].Disjoint(new Line().Add(i).lo,new Line().Add(i).hi))m.g[i]=m.order[s];
      Console.WriteLine("candidate "+String.Concat(m.g));
    }
    Console.WriteLine("checked "+axis+" "+baseCount+" "+m.nodes+" "+ok);
 }
}
