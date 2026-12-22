// Repartition up to twenty OA words at once. Alternative coordinates and
// the nineteen prescribed rows of the orthogonal array are never edited.
using System;
using System.IO;
using System.Linq;
using System.Numerics;
public class Blocks48 {
    int[] V=new int[500],ids=new int[20],masks=new int[50];
    int[,] due=new int[20,5];
    int n,dim,p,q,fixedSet,oldMask,best,select,ways;

    uint rng;
    int Next(int n){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return (int)(rng%(uint)n);}
    int Cost(){
        int miss=0;
        for(int a=0;a<5;a++)for(int b=0;b<a;b++){
            bool[] used=new bool[100];
            for(int w=0;w<500;w+=5){
                int k=V[w+a]*10+V[w+b];
                if(used[k])miss++;used[k]=true;
            }
        }
        return miss;
    }
    void Search(int k,int m,int need,int faults){
        if(k==20){
            if(m==oldMask)return;
            if(faults<best){best=faults;ways=0;}
            if(Next(++ways)==0)select=m;
            return;
        }
        for(int i=0;i<2;i++){
            int bit=i^(oldMask>>k&1);
            if(bit>need||20-k-1<need-bit)continue;
            int t=m|(bit<<k),e=faults;
            for(int j=1;j<=due[k,0];j++){
                int r=due[k,j],v=r&t;
                if(v==0||v==r)e++;
            }
            if(e<=best)Search(k+1,t,need-bit,e);
        }
    }
    int Update(int a,int x,int y,int room,bool apply){
        dim=a;p=x;q=y;n=0;int count=0;oldMask=0;fixedSet=0;
        Array.Clear(masks,0,50);
        for(int w=0;w<500;w+=5)if(V[w+a]==p||V[w+a]==q){
            if(w<95)fixedSet++;
            ids[n]=w;
            if(V[w+a]==q)oldMask|=1<<n;
            for(int d=0;d<5;d++)if(d!=a)masks[10*d+V[w+d]]|=1<<n;
            due[n,0]=0;n++;
        }
        if(n!=20)throw new Exception();
        int start=oldMask&((1<<fixedSet)-1),already=0;
        for(int j=0;j<50;j++){
            int r=masks[j];
            if((r&(r-1))==0)continue;
            int last=BitOperations.Log2((uint)r);
            if((r&oldMask)==0||(r&oldMask)==r){count++;if(last<fixedSet)already++;}
            if(last>=fixedSet)due[last,++due[last,0]]=r;
        }
        best=count+room;ways=0;
        if(best>=already)Search(fixedSet,start,10-BitOperations.PopCount((uint)start),already);
        if(ways==0)return 100;
        if(apply)for(int k=fixedSet;k<n;k++)V[ids[k]+dim]=((select>>k)&1)==0?p:q;
        return best-count;
    }
    public static void Run(string csv,string dir,int seed,int limit){
        var o=new Blocks48{rng=(uint)(seed+104729)};
        int[] z=File.ReadAllText(csv).Trim().Split(',').Select(int.Parse).ToArray();
        for(int t=0;t<100;t++){
            int r=t<10?0:t<19?t-9:1+(t-19)/9,c=t<10?t:t<19?0:1+(t-19)%9;
            o.V[5*t]=r;o.V[5*t+1]=c;
            for(int k=0;k<3;k++)o.V[5*t+2+k]=z[k*100+10*r+c];
        }
        int val=o.Cost(),record=val,moves=0;
        int[] snapshot=(int[])o.V.Clone(),freq=new int[4];
        for(int a=0;a<5;a++)for(int p=0;p<10;p++)for(int q=0;q<p;q++){
            int change=o.Update(a,p,q,1,false);
            freq[change<0?0:change==0?1:change==1?2:3]++;
        }
        Console.WriteLine("ROOT48 "+val+" "+String.Join(",",freq));
        for(int t=1;t<=limit&&val>0;t++){
            int a=o.Next(5),p=o.Next(10),q=(p+1+o.Next(9))%10;
            int room=(val<=record+seed%6+1&&o.Next(1000)<15)?2:(val<=record+seed%6+2&&o.Next(1000)<70?1:0);
            int diff=o.Update(a,p,q,room,true);
            if(diff<100){
                val+=diff;moves++;
                if(val<record ||(moves%1000==0)){
                    if(val!=o.Cost())throw new Exception("objective mismatch");
                    if(val<record){
                        record=val;
                        Array.Copy(o.V,snapshot,500);
                        Console.WriteLine("ADVANCE48 "+t+" "+record);
                        File.WriteAllText(Path.Combine(dir,"blocks"+seed+".txt"),String.Join("",snapshot)+"\n");
                    }
                }
            }
            if(t%250000==0)Console.WriteLine("CYCLE48 "+t+" "+moves+" "+val+" "+record);
            if(t%5000==0&&val>record){Array.Copy(snapshot,o.V,500);val=record;}
        }
    }
}
