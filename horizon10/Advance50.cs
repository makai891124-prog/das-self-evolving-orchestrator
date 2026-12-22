using System;
using System.Linq;
using System.Numerics;
using System.Collections.Generic;
using System.IO;

// Reuse the enumerators in Jump49.cs. advance50.ps1 combines both sources
// as partial classes in memory, leaving the older file unchanged.
public sealed partial class Jump49 {
    static readonly int[][] roles50 = {
      new[]{0,1,2},new[]{0,2,1},new[]{1,0,2},new[]{1,2,0},new[]{2,0,1},new[]{2,1,0}
    };
    long triangles50,hits50;
    int best50=99999;
    static byte[][] Rotate(string[] digits,int axis) {
      var result=digits.Select(_=>new byte[100]).ToArray();
      for(int i=0;i<100;i++) {
        int[] a={i/10,i%10,digits[0][i]-'0'};
        int p=10*a[(axis+1)%3]+a[(axis+2)%3];
        result[0][p]=(byte)a[axis];
        for(int t=1;t<=2;t++)result[t][p]=(byte)(digits[t][i]-'0');
      }
      return result;
    }
    void Inspect50(byte[][] grids,int total,int worst,StreamWriter output) {
      ++triangles50;
      Span<ulong> f=stackalloc ulong[3];
      for(int cell=0;cell<100;cell++) {
        for(int u=0;u<3;u++)f[u]=Match(grids[u],cell/10,cell%10);
        for(int flip=0;flip<2;flip++) {
          int r=flip==0?cell/10:cell%10;
          if(flip==1)for(int u=0;u<3;u++)f[u]=Inverse(f[u]);
          for(int t=0;t<3;t++) {
            ulong inv=Inverse(f[t]);
            ulong p=Compose(inv,f[roles50[2*t][1]]);
            int two=Support(p,r);
            if(two==0)continue;
            ulong q=Compose(inv,f[roles50[2*t][2]]);
            if(Support(q,r)!=two)continue;
            for(int swap=0;swap<2;swap++){
              ulong rows=swap==0?Align(p,q,r,two):Align(q,p,r,two);
              if(rows==0)continue;
              ++hits50;
              int score=1000*worst+total;
              if(score>=best50)continue;
              best50=score;
              ulong cols=Compose(f[t],rows);
              var role=roles50[2*t+swap];
              var final=role.Select(j=>Project(flip==0?grids[j]:Enumerable.Range(0,100).Select(i=>grids[j][i%10*10+i/10]).ToArray(),rows,cols)).ToArray();
              string line="record "+(100-worst)+" "+(300-total)+" "+cell+" "+flip+" "+String.Concat(role)+" "+rows+" "+cols;
              Console.WriteLine(line);
              output.WriteLine(line);
              output.WriteLine(String.Join(" ",final));
              output.WriteLine(String.Join(" ",grids.Select(g=>String.Concat(g))));
            }
          }
        }
      }
    }
    public static void Sweep50(string[] digits,int axis,int[] cap,int threshold,string destination) {
      var j=new Jump49();
      var src=Rotate(digits,axis);
      j.pools=src.Select((g,i)=>Pool(g,cap[i])).ToArray();
      j.Setup();
      var X=j.pools[0];var Y=j.pools[1];var Z=j.pools[2];
      using(var output=new StreamWriter(destination)){
        output.AutoFlush=true;
        string head="sizes "+X.Count+" "+Y.Count+" "+Z.Count;
        Console.WriteLine(head);
        output.WriteLine(head);
        long pairs=0;
        var yz=j.plans[1,2];var zy=j.plans[2,1];
        var yx=j.plans[1,0];var xy=j.plans[0,1];
        var zx=j.plans[2,0];var xz=j.plans[0,2];
        for(int b=0;b<Y.Count;b++) {
          for(int c=0;c<Z.Count;c++) {
            if(Lower(yz[b],zy[c])>threshold)continue;
            int d=Defect(Y[b],Z[c]);
            if(d>threshold)continue;
            pairs++;
            for(int a=0;a<X.Count;a++){
              if(Lower(yx[b],xy[a])>threshold||Lower(zx[c],xz[a])>threshold)continue;
              int p=Defect(X[a],Y[b]);
              if(p>threshold)continue;
              int q=Defect(X[a],Z[c]);
              if(q>threshold)continue;
              j.Inspect50(new[]{X[a],Y[b],Z[c]},d+p+q,Math.Max(d,Math.Max(p,q)),output);
            }
          }
          if(b%10000==0)Console.WriteLine("sweep "+b+" "+pairs+" "+j.triangles50);
        }
        string summary="final "+pairs+" "+j.triangles50+" "+j.hits50;
        output.WriteLine(summary);
        Console.WriteLine(summary);
      }
    }
}

public sealed partial class OneMore49 {
    long exact;
    long[,] table50=new long[11,11];
    void Count50(int k,int a,int b,ulong lo,ulong hi) {
      nodes++;
      if(k==10){++table50[a,b];++exact;return;}
      int reserve=0;
      for(int j=9;j>k;j--){
        bool ok=false;
        foreach(var q in candidates[j]){
          if(q.x+q.y+reserve>a+b)return;
          if(q.x<=a&&q.y<=b&&q.Disjoint(lo,hi)){
             reserve+=q.x+q.y;ok=true;break;
          }
        }
        if(!ok)return;
      }
      foreach(var q in candidates[k]){
         if(q.x+q.y+reserve>a+b)break;
         if(q.x>a||q.y>b||!q.Disjoint(lo,hi))continue;
         Count50(k+1,a-q.x,b-q.y,lo|q.lo,hi|q.hi);
      }
    }
    public static string Free50(string[] input,int axis) {
      int[][] data=input.Select(t=>t.Select(z=>z-'0').ToArray()).ToArray();
      var m=new OneMore49{g=data[axis],x=data[(axis+1)%3],y=data[(axis+2)%3]};
      var rows=new Line[10][];
      for(int s=0;s<10;s++){
        var variants=new List<Line>();
        m.Generate(s,0,1023,0,0,new Line(),variants);
        rows[s]=variants.OrderBy(q=>q.x+q.y).ToArray();
      }
      m.order=Enumerable.Range(0,10).OrderBy(i=>rows[i].Count(q=>q.x+q.y<=rows[i][0].x+rows[i][0].y+1)).ToArray();
      m.candidates=m.order.Select(k=>rows[k]).ToArray();
      m.Count50(0,10,10,0,0);
      string result=axis+" "+m.nodes+" "+m.exact;
      for(int x=0;x<11;x++)for(int y=0;y<11;y++)if(m.table50[x,y]>0)
          result+=" "+(90+x)+","+(90+y)+","+m.table50[x,y];
      return result;
    }
}

// Separate checker for isolation. For each symbol independently, iterate
// lexicographic permutations of the unused columns in row order. Encode
// all placements by BigInteger cell masks. No Jump49 search routine is used.
public sealed class Audit50 {
  struct RowSet {
    public BigInteger mask;
    public int x,y;
  }
  static bool Next(int[] cols){
      int j=cols.Length-2;
      while(j>=0&&cols[j]>=cols[j+1])j--;
      if(j<0)return false;
      int i=cols.Length-1;
      while(cols[i]<=cols[j])--i;
      (cols[i],cols[j])=(cols[j],cols[i]);
      Array.Reverse(cols,j+1,cols.Length-j-1);
      return true;
  }
  static RowSet[] Placements(string q,string a,string b,int label){
      var all=new List<RowSet>();
      int border=Enumerable.Range(0,10).Single(i=>q[i*10]-'0'==label);
      var cols=Enumerable.Range(1,9).Where(i=>i!=label).ToArray();
      do{
          int k=0;
          int x=0,y=0;
          ulong lo=0,hi=0;
          for(int r=0;r<10;r++) {
              int c=r==0 ? label : (r==border ? 0 : cols[k++]);
              int v=10*r+c;
              if(r<5)lo|=1UL<<v;else hi|=1UL<<(v-50);
              x|=1<<(a[v]-'0'); y|=1<<(b[v]-'0');
          }
          all.Add(new RowSet{mask=(new BigInteger(hi)<<50)|lo,
            x=10-BitOperations.PopCount((uint)x),y=10-BitOperations.PopCount((uint)y)});
      }while(Next(cols));
      return all.OrderBy(t=>t.x+t.y).ToArray();
  }
  RowSet[][] sets;
  int[] prefix;
  long Visit(int pos,int x,int y,BigInteger used) {
      if(pos==10)return 1;
      int left=x+y-prefix[pos+1];
      if(left<0)return 0;
      for(int i=pos+1;i<10;i++){
          var q=sets[i];
          int low=q[0].x+q[0].y;
          bool found=false;
          foreach(var t in q){
             if(t.x+t.y-low>left)return 0;
             if((t.mask&used)==BigInteger.Zero) {
               left-=t.x+t.y-low;found=true;break;
             }
          }
          if(!found)return 0;
      }
      long count=0;
      foreach(var candidate in sets[pos]){
        if(candidate.x+candidate.y>left)break;
        if(candidate.x>x||candidate.y>y||(candidate.mask&used)!=BigInteger.Zero)continue;
        count+=Visit(pos+1,x-candidate.x,y-candidate.y,used|candidate.mask);
      }
      return count;
  }
  public static long Count(string[] input,int axis) {
      var check=new Audit50();
      check.sets=Enumerable.Range(0,10)
        .Select(s=>Placements(input[axis],input[(axis+1)%3],input[(axis+2)%3],s))
        .OrderBy(p=>p.Count(t=>t.x+t.y<=p[0].x+p[0].y+1)).ToArray();
      check.prefix=new int[11];
      for(int i=9;i>=0;i--)
          check.prefix[i]=check.prefix[i+1]+check.sets[i][0].x+check.sets[i][0].y;
      return check.Visit(0,10,10,BigInteger.Zero);
  }
}

public sealed class Advance50 {
 struct Line {
   public ulong a,b;
   public int cost;
   public bool Free(ulong low,ulong high)=>((a&low)|(b&high))==0;
   public Line Set(int pos) {
     var x=this;
     if(pos<64)x.a|=1UL<<pos;else x.b|=1UL<<(pos-64);
     return x;
   }
   public void Place(int[] grid,int label) {
     for(ulong m=a;m!=0;m&=m-1)grid[BitOperations.TrailingZeroCount(m)]=label;
     for(ulong m=b;m!=0;m&=m-1)grid[64+BitOperations.TrailingZeroCount(m)]=label;
   }
 }
 public sealed class Grid {
   public int[] g;
   public int cost,k;
   public override string ToString()=>String.Concat(g);
 }
 int[] center,wing;
 int[] labels,columns=new int[10];
 int[] baseCost=new int[10];
 Line[] orig=new Line[10],choice=new Line[10];
 Line[][] options=new Line[10][];
 List<Grid> pool=new List<Grid>();
 int k,limit;
 long nodes;
 void Match(int s,int row,int left,int seen,Line p,List<Line> dst) {
    if(row==10) {
      if(p.a==orig[s].a&&p.b==orig[s].b)return;
      p.cost=10-BitOperations.PopCount((uint)seen);
      if(p.cost<=limit)dst.Add(p);
      return;
    }
    int avail=left & (row==0 ? 1<<s : wing[10*row]==s ? 1 : columns[row]&1022);
    while(avail!=0) {
      int bit=avail&-avail;
      avail-=bit;
      int pos=10*row+BitOperations.TrailingZeroCount((uint)bit);
      Match(s,row+1,left^bit,seen|1<<center[pos],p.Set(pos),dst);
    }
 }
 void Join(int pos,int avail,ulong a,ulong b) {
    nodes++;
    if(pos==k) {
      var g=(int[])wing.Clone();
      for(int j=0;j<k;j++)choice[j].Place(g,labels[j]);
      pool.Add(new Grid{g=g,cost=10-avail,k=k});return;
    }
    int reserve=0;
    for(int j=k-1;j>pos;j--){
      bool found=false;
      foreach(var q in options[labels[j]]) {
         if(q.cost+reserve>avail)return;
         if(q.Free(a,b)){reserve+=q.cost;found=true;break;}
      }
      if(!found)return;
    }
    foreach(var q in options[labels[pos]]){
       if(q.cost+reserve>avail)break;
       if(!q.Free(a,b))continue;
       choice[pos]=q;
       Join(pos+1,avail-q.cost,a|q.a,b|q.b);
    }
 }
 void Subset(int set) {
    k=BitOperations.PopCount((uint)set);
    limit=10;
    for(int i=0;i<10;i++)if((set>>i&1)==0)limit-=baseCost[i];
    if(limit<0)return;
    Array.Clear(columns,0,10);
    for(int i=0;i<100;i++)if((set>>wing[i]&1)!=0)columns[i/10]|=1<<(i%10);
    int reserve=0;
    for(int i=0;i<10;i++)if((set>>i&1)!=0) {
      var lines=new List<Line>();
      Match(i,0,1023,0,new Line(),lines);
      if(lines.Count==0)return;
      options[i]=lines.OrderBy(t=>t.cost).ToArray();
      reserve+=options[i][0].cost;
      if(reserve>limit)return;
    }
    labels=Enumerable.Range(0,10).Where(i=>(set>>i&1)!=0).OrderBy(i=>options[i].Count(q=>q.cost<=limit-reserve+options[i][0].cost)).ToArray();
    Join(0,limit,0,0);
 }
 public static Grid[] Pool(string center,string wing,int cap) {
    var o=new Advance50{center=center.Select(x=>x-'0').ToArray(),wing=wing.Select(x=>x-'0').ToArray()};
    for(int i=0;i<100;i++)o.orig[o.wing[i]]=o.orig[o.wing[i]].Set(i);
    for(int s=0;s<10;s++) o.baseCost[s]=10-Enumerable.Range(0,100).Where(i=>o.wing[i]==s).Select(i=>o.center[i]).Distinct().Count();
    for(int k=0;k<=cap;k++) {
      int initial=o.pool.Count;
      for(int set=0;set<1024;set++)if(BitOperations.PopCount((uint)set)==k)o.Subset(set);
      Console.WriteLine(k+" "+(o.pool.Count-initial)+" "+o.nodes);
    }
    return o.pool.ToArray();
 }
 public static int Loss(int[] x,int[] y) {
    ulong a=0,b=0;
    for(int i=0;i<100;i++) {
        int v=x[i]*10+y[i];
        if(v<64)a|=1UL<<v;else b|=1UL<<(v-64);
    }
    return 100-BitOperations.PopCount(a)-BitOperations.PopCount(b);
 }
 struct Frame {
    public ulong x,y,m,n;
    public Frame(int[] grid,string self,string other,bool right) {
      var changed=new Line();var seen=new Line();
      int set=0;
      for(int i=0;i<100;i++) {
         if(grid[i]!=self[i]-'0')set|=1<<grid[i];
         int z=other[i]-'0';
         seen=seen.Set(right ? z*10+grid[i] : grid[i]*10+z);
      }
      for(int i=0;i<100;i++)if((set>>(right? i%10 : i/10)&1)!=0)changed=changed.Set(i);
      x=~seen.a;y=~seen.b&((1UL<<36)-1);m=~changed.a;n=~changed.b;
    }
    public int Lower(Frame r) => BitOperations.PopCount((r.x&m)|(x&r.m))+BitOperations.PopCount((r.y&n)|(y&r.n));
 }
 public static void Pair(string[] grids,int center,int leftK,int rightK,string outFile) {
    int left=(center+1)%3,right=(center+2)%3;
    var L=Pool(grids[center],grids[left],leftK);
    var R=Pool(grids[center],grids[right],rightK);
    var U=L.Select(g=>new Frame(g.g,grids[left],grids[right],false)).ToArray();
    var V=R.Select(g=>new Frame(g.g,grids[right],grids[left],true)).ToArray();
    long[] stat=new long[12];
    long best=200000,checkedCount=0;
    Console.WriteLine("product "+L.Length+" "+R.Length);
    using(var output=new StreamWriter(outFile)){
      output.AutoFlush=true;
      for(int i=0;i<L.Length;i++)for(int j=0;j<R.Length;j++) {
         if(U[i].Lower(V[j])>11)continue;
         checkedCount++;
         var x=L[i];var y=R[j];
         int d=Loss(x.g,y.g);
         if(d>11)continue;
         stat[d]++;
         if(d<=10) {
            string[] hit=(string[])grids.Clone();
            hit[left]=x.ToString(); hit[right]=y.ToString();
            output.WriteLine("hit "+x.k+" "+y.k+" "+(100-x.cost)+" "+(100-y.cost)+" "+(100-d)+" "+String.Join(" ",hit));
         }
         int v=Math.Max(d,Math.Max(x.cost,y.cost))*1000+d+x.cost+y.cost;
         if(v>=best)continue;
         best=v;
         string log="best "+x.k+" "+y.k+" "+(100-x.cost)+" "+(100-y.cost)+" "+(100-d);
         Console.WriteLine(log);
         output.WriteLine(log);
         string[] tmp=(string[])grids.Clone();
         tmp[left]=x.ToString();tmp[right]=y.ToString();
         output.WriteLine(String.Join(" ",tmp));
      }
      output.WriteLine("visited "+checkedCount);
      output.WriteLine("hist "+String.Join(" ",stat));
      output.WriteLine("left "+String.Join(" ",Enumerable.Range(0,leftK+1).Select(k=>L.Count(t=>t.k==k))));
      output.WriteLine("right "+String.Join(" ",Enumerable.Range(0,rightK+1).Select(k=>R.Count(t=>t.k==k))));
    }
 }
}
