// Each partition has a unique ordering: positive lines, neutral lines,
// then negative lines sorted by cost and by row-ordered column word.
using System;
using System.Numerics;
using System.Collections.Generic;
using System.IO;

public sealed class Escape51 {
    struct Line {
        public ulong lo,hi,key;
        public int cost;
        public bool Fits(ulong l,ulong h) => ((lo&l)|(hi&h))==0;
        public int Col(int row)=>(int)(key>>(36-4*row))&15;
    }
    int[] x=new int[100], y=new int[100];
    List<Line> plus=new List<Line>();
    List<Line>[] flat=new List<Line>[11];
    Line[] stack=new Line[10];
    int goal, floor, best, maxCommon, maxEarly,requireGain;
    long posNodes, flatNodes, endNodes, total;
    Dictionary<int,long> hist=new Dictionary<int,long>();
    List<string> witnesses=new List<string>();
    public Escape51(){
        for(int i=0;i<11;i++)flat[i]=new List<Line>();
    }
    void Build(int row,int cols,int a,int b,Line t) {
        if(row==100){
            if(t.cost==2)flat[0].Add(t);
            else plus.Add(t);
            return;
        }
        for(int m=cols;m!=0;m&=m-1){
            int c=BitOperations.TrailingZeroCount((uint)m),i=row+c;
            int cost=t.cost+((x[i]&a)==0?0:1)+((y[i]&b)==0?0:1);
            if(cost>2)continue;
            var u=t;
            u.cost=cost;
            u.key=(t.key<<4)|(uint)c;
            if(i<50)u.lo|=1UL<<i;else u.hi|=1UL<<(i-50);
            Build(row+10,cols^(1<<c),a|x[i],b|y[i],u);
        }
    }

    // Authoritative score and witness of the ten-line partition.
    void Record(int slack,int common,int gain){
        int score=280+goal+slack;
        total++;
        if(score>best)best=score;
        int id=(score-200)*10000+common*100+gain;
        hist.TryGetValue(id,out long count);
        hist[id]=count+1;
        char[] s=new char[100];
        int exact=0;
        for(int i=0;i<10;i++){
            exact+=stack[i].cost;
            for(int r=0;r<10;r++){
                int j=r*10+stack[i].Col(r);
                if(s[j]!=0)throw new Exception("overlap");
                s[j]=(char)('0'+stack[i].Col(0));
            }
        }
        if(300-exact!=score)throw new Exception("score");
        witnesses.Add(id+":"+new string(s));
    }

    // All remaining lines incur a loss relative to 18. The least loss is
    // at most the integral average of the remaining allowance.
    void End(int n,ulong lo,ulong hi,int room,int mincost,ulong last,int common,int gain){
        endNodes++;
        if(n==10){Record(room,common,gain);return;}
        if(room<(10-n)*(mincost-2))return;
        Match(n,lo,hi,room,mincost,last,common,gain,2+room/(10-n),
              0,1023,0,0,new Line());
    }

    void Match(int n,ulong lo,ulong hi,int room,int mincost,ulong last,int common,int gain,
               int cap,int row,int cols,int a,int b,Line t){
        if(row==100){
            if(t.cost<mincost||(t.cost==mincost&&t.key<=last))return;
            stack[n]=t;
            End(n+1,lo|t.lo,hi|t.hi,room+2-t.cost,t.cost,t.key,common,gain);
            return;
        }
        int free=cols&~(int)(row<50?lo>>row:hi>>(row-50));
        for(int m=free;m!=0;m&=m-1){
            int c=BitOperations.TrailingZeroCount((uint)m),i=row+c;
            int cost=t.cost+((x[i]&a)==0?0:1)+((y[i]&b)==0?0:1);
            if(cost>cap)continue;
            var u=t;
            u.cost=cost;
            u.key=(t.key<<4)|(uint)c;
            if(i<50)u.lo|=1UL<<i;else u.hi|=1UL<<(i-50);
            Match(n,lo,hi,room,mincost,last,common,gain,cap,
                  row+10,cols^(1<<c),a|x[i],b|y[i],u);
        }
    }

    // With no room left to pay for a line of cost >=3, every still-free
    // cell needs a neutral line. Pick a forced cell if there is one.
    const ulong Full=(1UL<<50)-1;
    void Fill(int n,ulong lo,ulong hi,int common,int gain,List<Line> candidates){
        flatNodes++;
        if(n==10){Record(0,common,gain);return;}
        if(candidates.Count<10-n)return;
        ulong a=0,b=0,d=0,e=0;
        foreach(var v in candidates){
            d|=a&v.lo;e|=b&v.hi;a|=v.lo;b|=v.hi;
        }
        if((lo|a)!=Full||(hi|b)!=Full)return;
        ulong sl=a&~d,sh=b&~e;
        if((sl|sh)==0)sl=a;
        if(sl!=0){sl&=0UL-sl;sh=0;}else sh&=0UL-sh;
        foreach(var u in candidates){
            if(u.Fits(sl,sh))continue;
            stack[n]=u;
            var next=flat[n+1];
            next.Clear();
            foreach(var v in candidates)if(v.Fits(u.lo,u.hi))next.Add(v);
            Fill(n+1,lo|u.lo,hi|u.hi,common,gain,next);
        }
    }

    void Neutral(int n,ulong lo,ulong hi,int room,int common,int gain,List<Line> candidates){
        if(room==0){Fill(n,lo,hi,common,gain,candidates);return;}
        flatNodes++;
        if(10-n<=room)End(n,lo,hi,room,3,0,common,gain);
        if(n==10)return;
        int need=10-n-room;
        for(int i=0;i<candidates.Count&&i+need<=candidates.Count;i++){
            var u=candidates[i];
            stack[n]=u;
            var next=flat[n+1];
            next.Clear();
            for(int j=i+1;j<candidates.Count;j++){
                var v=candidates[j];
                if(v.Fits(u.lo,u.hi))next.Add(v);
            }
            if(next.Count>=need-1)
                Neutral(n+1,lo|u.lo,hi|u.hi,room,common,gain,next);
        }
    }

    void Positive(int start,int n,ulong lo,ulong hi,int common,int gain){
        posNodes++;
        if(common>maxCommon)maxCommon=common;
        if(gain>maxEarly)maxEarly=gain;
        if(gain>=goal && gain>=requireGain){
            var options=flat[n];
            if(n>0){
                options.Clear();
                foreach(var v in flat[0])if(v.Fits(lo,hi))options.Add(v);
            }
            if(options.Count>=10-n-gain+goal)
                Neutral(n,lo,hi,gain-goal,common,gain,options);
        }
        for(int j=start;j<plus.Count;j++){
            var t=plus[j];
            if(!t.Fits(lo,hi))continue;
            stack[n]=t;
            Positive(j+1,n+1,lo|t.lo,hi|t.hi,common+(t.cost==0?1:0),gain+2-t.cost);
        }
    }

    string Test(string input,int min){
        var cells=input.Split(' ');
        string q=cells[3],w=cells[4];
        int axis=int.Parse(cells[2]);
        for(int j=0;j<100;j++){
            int r=j/10,c=j%10,z=q[j]-'0';
            int i=axis==0?10*c+z:axis==1?10*r+z:j;
            x[i]=1<<(axis==0?r:axis==1?c:z);
            y[i]=1<<(w[j]-'0');
        }
        plus.Clear();flat[0].Clear();
        hist.Clear();witnesses.Clear();
        posNodes=flatNodes=endNodes=total=0;
        floor=min;
        best=maxCommon=maxEarly=0;
        goal=floor-280;
        Build(0,1023,0,0,new Line());
        Positive(0,0,0,0,0,0);
        var fields=new List<string>();
        fields.Add(cells[0]+" "+cells[1]+" "+cells[2]);
        fields.Add(plus.Count+" "+flat[0].Count+" "+maxCommon+" "+maxEarly);
        fields.Add(posNodes+" "+flatNodes+" "+endNodes+" "+total+" "+best);
        fields.AddRange(witnesses);
        return String.Join(" ",fields);
    }
    public static void Run(string source,string target,int min,int start,int count){
        var e=new Escape51();
        int i=0;
        using(var wr=new StreamWriter(target)){
            foreach(string task in File.ReadLines(source)){
                if(i++<start)continue;
                if(i>start+count)break;
                var z=e.Test(task,min);
                wr.WriteLine(z);
                if(i%500==0){wr.Flush();Console.WriteLine(i);}
            }
        }
    }

    public static void Lock(){
        string input;
        while((input=Console.ReadLine())!=null){
            var s=input.Split(' ');
            var e=new Escape51{requireGain=int.Parse(s[5])};
            for(int threshold=280+e.requireGain;threshold>=265;threshold--){
                var z=e.Test(input,threshold);
                if(e.maxEarly!=e.requireGain)throw new Exception("immediate target");
                if(e.total>0){Console.WriteLine(z);break;}
            }
            if(e.total==0)throw new Exception("no witness above lock threshold");
        }
    }
}
