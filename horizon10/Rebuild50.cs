// Re-enumerate all row-column matchings with at most one repeated endpoint.
// No corner constraints. A coordinate of the center becomes the symbol axis.
using System;
using System.Collections.Generic;
using System.Numerics;
public sealed class Rebuild50 {
    struct Line {
        public ulong lo,hi;
        public int bonus;
    }
    List<Line> lines=new List<Line>();
    int[] a=new int[100], b=new int[100];
    int common;

    void Visit(int row,int free,int x,int y,int bonus,ulong lo,ulong hi){
        if(row==100){
            lines.Add(new Line{lo=lo,hi=hi,bonus=bonus});
            if(bonus==2) common++;
            return;
        }
        for(int left=free;left!=0;left&=left-1){
            int j=row+BitOperations.TrailingZeroCount((uint)left);
            int cost=((x&a[j])!=0 ? 1:0)+((y&b[j])!=0 ? 1:0);
            if(cost>=bonus)continue;
            Visit(row+10,free^(left&-left),x|a[j],y|b[j],bonus-cost,
                  j<64?lo|(1UL<<j):lo, j<64?hi:hi|(1UL<<(j-64)));
        }
    }

    int Best(int i,ulong lo,ulong hi,bool exact){
        int best=0;
        for(;i<lines.Count;i++){
            Line t=lines[i];
            if((exact && t.bonus<2)||(lo&t.lo)!=0||(hi&t.hi)!=0) continue;
            int v=(exact?1:t.bonus)+Best(i+1,lo|t.lo,hi|t.hi,exact);
            if(v>best)best=v;
        }
        return best;
    }

    void Test(string q,string w){
        int[] result=new int[5];
        for(int axis=0;axis<3;axis++){
            for(int j=0;j<100;j++){
                int r=j/10,c=j%10,z=q[j]-'0';
                int i=axis==0?10*c+z:axis==1?10*r+z:j;
                a[i]=1<<(axis==0?r:axis==1?c:z);
                b[i]=1<<(w[j]-'0');
            }
            common=0;
            lines.Clear();
            Visit(0,1023,0,0,2,0,0);
            result[2+axis]=Best(0,0,0,false);
            int m=Best(0,0,0,true);
            if(axis!=0 && (common!=result[0]||m!=result[1]))
                throw new Exception("projection mismatch");
            result[0]=common;
            result[1]=m;
        }
        Console.WriteLine(String.Join(" ",result));
    }

    public static void Run(){
        var solver=new Rebuild50();
        string line;
        while((line=Console.ReadLine())!=null){
            string[] pair=line.Split(' ');
            solver.Test(pair[0],pair[1]);
        }
    }
}
