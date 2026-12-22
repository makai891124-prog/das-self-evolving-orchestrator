using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;
using System.Numerics;

// Combined with Jump49.cs and portions of the earlier complete matching
// routines by transit51.ps1. A line in this class places one output label.
// It may miss at most two distinct labels in the fixed board.
public sealed class Transit51 {
 static readonly string[] border={"0123456789","0214367895","0341275968"};
 struct Line {
   public ulong a,b;
   public bool Clear(ulong lo,ulong hi)=>((a&lo)|(b&hi))==0;
   public Line Mark(int i){
      var n=this;
      if(i<64)n.a|=1UL<<i;else n.b|=1UL<<(i-64);
      return n;
   }
 }
 int[] fixedGrid;
 string first;
 List<Line>[,] available=new List<Line>[10,3];
 Line[] place=new Line[10];
 Line[][] opts=new Line[10][];
 long visits;
 int k,expensive;
 StreamWriter writer;
 int[] counts=new int[5];
 void Fill(int s,int row,int free,int seen,int loss,Line path) {
    if(row==10){available[s,loss].Add(path);return;}
    int avail=free&(row==0?1<<s : first[row]-'0'==s?1:1022);
    for(int m=avail;m!=0;m&=m-1){
       int col=BitOperations.TrailingZeroCount((uint)m);
       int i=10*row+col;
       int mark=1<<fixedGrid[i];
       int d=loss+((seen&mark)==0?0:1);
       if(d<=2)Fill(s,row+1,free^(1<<col),seen|mark,d,path.Mark(i));
    }
 }
 void Search(int todo,ulong lo,ulong hi){
    ++visits;
    if(todo==0){
       counts[k]++;
       char[] q=new char[100];
       for(int s=0;s<10;s++){
         for(ulong bits=place[s].a;bits!=0;bits&=bits-1)
            q[BitOperations.TrailingZeroCount(bits)]=(char)('0'+s);
         for(ulong bits=place[s].b;bits!=0;bits&=bits-1)
            q[64+BitOperations.TrailingZeroCount(bits)]=(char)('0'+s);
       }
       writer.WriteLine(k+" "+new string(q));return;
    }
    int best=int.MaxValue,chosen=-1;
    // Exact transversals first, then labels allowed to repeat a value.
    int active=(todo&~expensive)==0?todo:(todo&~expensive);
    for(int m=active;m!=0;m&=m-1){
       int s=BitOperations.TrailingZeroCount((uint)m),count=0;
       foreach(var q in opts[s]){
         if(q.Clear(lo,hi)&&++count>=best)break;
       }
       if(count==0)return;
       if(count<best){chosen=s;best=count;}
    }
    foreach(var q in opts[chosen])if(q.Clear(lo,hi)){
       place[chosen]=q;
       Search(todo^(1<<chosen),lo|q.a,hi|q.b);
    }
 }
 void Solve(int max){
    var arr=new Line[10,3][];
    for(int s=0;s<10;s++) {
       for(int t=0;t<=2;t++)available[s,t]=new List<Line>();
       Fill(s,0,1023,0,0,new Line());
       for(int t=0;t<=2;t++)arr[s,t]=available[s,t].ToArray();
    }
    // For total loss <=4, each positive row loss is <=2 and <=
    // the sum of the others. For any chosen support the possibilities
    // are all ones, two twos, or one two and two ones.
    for(int mask=0;mask<1024;mask++){
       k=BitOperations.PopCount((uint)mask);
       if(k==1||k>max)continue;
       expensive=mask;
       for(int s=0;s<10;s++)opts[s]=arr[s,mask>>s&1];
       Search(1023,0,0);
       if(k==2){
         k=4;
         for(int s=0;s<10;s++)if((mask>>s&1)!=0)opts[s]=arr[s,2];
         Search(1023,0,0);
       }else if(k==3){
         k=4;
         for(int s=0;s<10;s++)if((mask>>s&1)!=0) {
           opts[s]=arr[s,2];Search(1023,0,0);opts[s]=arr[s,1];
         }
       }
    }
 }
 public static void Run(string[] labels,int max,string path) {
    if(max!=4)throw new ArgumentOutOfRangeException();
    using(var output=new StreamWriter(path)){
      int n=0;
      foreach(var g in labels){
         int origin=g[0]-'0';
         for(int role=0;role<3;role++)if(role!=origin){
           output.WriteLine("case "+g+" "+role);
           var solver=new Transit51{fixedGrid=g.Substring(1).Select(c=>c-'0').ToArray(),first=border[role],writer=output};
           solver.Solve(max);
           string end="stop "+solver.visits+" "+String.Join(" ",solver.counts);
           output.WriteLine(end);
           output.Flush();
           Console.WriteLine(n+" "+origin+" "+role+" "+end);
         }
         ++n;
      }
    }
 }
}

public sealed partial class OneMore49 {
 public static void Test51(string file,int budget,string path){
    string[] input=new[]{"0123456789","0214367895","0341275968"};
    int axis=0,s=0,t=0;
    using(var dest=new StreamWriter(path)){
      dest.AutoFlush=true;
      foreach(string line in File.ReadLines(file)){
        var fields=line.Split(' ');
        if(fields[0]=="case"){
           s=fields[1][0]-'0';
           t=int.Parse(fields[2]);
           input[s]=fields[1].Substring(1);
           axis=3-t-s;
           continue;
        }
        if(fields[0]=="stop")continue;
        input[t]=fields[1];
        string border=new[]{"0123456789","0214367895","0341275968"}[axis];
        input[axis]=String.Concat(border.Select(c=>c+"000000000"));
        var hits=Complete(input,axis,budget,2*budget,out var cost);
        dest.WriteLine("branch "+s+" "+t+" "+fields[0]+" "+cost+" "+hits.Count);
        foreach(string h in hits) {
          input[axis]=h;
          dest.WriteLine("hit "+Describe(input)+" "+String.Join(" ",input));
          Console.WriteLine("hit "+Describe(input));
        }
      }
    }
 }
}

public sealed partial class Jump49 {
 static byte[][] Filter51(byte[] seed,byte[] pivot,int k) {
    if(k>=10){
       var all=Pool(seed,k);
       var keep=all.Where(g=>Defect(g,pivot)<=10).ToArray();
       Console.WriteLine("pool "+k+" "+all.Count+" "+keep.Length);
       return keep;
    }
    return Advance50.Pool(String.Concat(pivot),String.Concat(seed),k).Select(x=>x.g.Select(t=>(byte)t).ToArray()).ToArray();
 }
 public static void Anchor51(string[] digits,int pivot,int ku,int kv,string dest) {
   var src=Rotate(digits,2);
   var j=new Jump49();
   int t=(pivot+1)%3,z=(pivot+2)%3;
   using(var output=new StreamWriter(dest)){
     output.AutoFlush=true;
     var left=Filter51(src[t],src[pivot],ku);
     var right=Filter51(src[z],src[pivot],kv);
     j.pools=src.Select(g=>new List<byte[]>{g}).ToArray();
     j.pools[t]=left.ToList();j.pools[z]=right.ToList();
     j.Setup();
     var ld=left.Select(g=>Defect(g,src[pivot])).ToArray();
     var rd=right.Select(g=>Defect(g,src[pivot])).ToArray();
     var lower1=j.plans[t,z];var lower2=j.plans[z,t];
     int[] buckets=new int[31];
     var result=(byte[][])src.Clone();
     for(int x=0;x<left.Length;x++) {
       result[t]=left[x];
       for(int y=0;y<right.Length;y++){
          if(Lower(lower1[x],lower2[y])>10)continue;
          result[z]=right[y];
          int w=Defect(left[x],right[y]);
          if(w>10)continue;
          int total=ld[x]+rd[y]+w;
          buckets[total]++;
          if(total>28)continue;
          j.Inspect50(result,total,Math.Max(w,Math.Max(ld[x],rd[y])),output);
       }
     }
     string line="final "+pivot+" "+ku+" "+kv+" "+left.Length+" "+right.Length+" "+buckets.Sum()+" "+j.triangles50+" "+j.hits50;
     output.WriteLine(line);
     output.WriteLine("buckets "+String.Join(" ",buckets));
     Console.WriteLine(line);
   }
 }
}
