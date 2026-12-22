// Search a strength-two array of 100 length-five words. Positions 0..18
// are exactly the prescribed cross. Every move preserves all five inventories.
using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;
public sealed class Array48 {
    int[] v=new int[500], used=new int[2500];
    int best=10000, cost, t, stream;
    uint seed;
    string dest;
    static int[] B={0,2,1,4,3,6,7,8,9,5},C={0,3,4,1,2,7,5,9,6,8};
    int Rand(int n) {seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return (int)(seed%(uint)n);}
    int Key(int w,int i,int j){return 100*(5*i+j)+10*v[w+i]+v[w+j];}
    void Init(string path){
        int[] raw=File.ReadAllText(path).Trim().Split(',').Select(int.Parse).ToArray();
        for(int t=0;t<100;t++){
            int i=t<10?0:t<19?t-9:1+(t-19)/9,j=t<10?t:t<19?0:1+(t-19)%9;
            v[t*5]=i;v[t*5+1]=j;
            for(int k=0;k<3;k++)v[t*5+2+k]=raw[100*k+10*i+j];
        }
        for(int i=0;i<10;i++){
            if(v[i*5+2]!=i||v[i*5+3]!=i||v[i*5+4]!=i)throw new Exception();
            int x=5*(i==0?0:i+9);
            if(v[x+2]!=i||v[x+3]!=B[i]||v[x+4]!=C[i])throw new Exception();
        }
        for(int i=0;i<5;i++){
            for(int q=0;q<10;q++)if(Enumerable.Range(0,100).Count(w=>v[5*w+i]==q)!=10)throw new Exception();
            for(int j=i+1;j<5;j++)for(int w=0;w<500;w+=5)if(used[Key(w,i,j)]++>0)cost++;
        }
        Save();
    }
    void Save(){
        int[] test=new int[2500];int d=0;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int w=0;w<500;w+=5)if(test[Key(w,i,j)]++>0)d++;
        if(d!=cost||!used.SequenceEqual(test))throw new Exception("delta mismatch");
        if(d<best){
            best=d;
            File.WriteAllText(Path.Combine(dest,"oa"+stream+".txt"),String.Join("",v)+"\n");
            Console.WriteLine("BEST48 "+stream+" "+t+" "+d);
        }
    }
    int[,] weights=new int[5,5];
    int[] age=new int[500];
    void Step(){
        int a=0,left=0,right=0;
        for(;;){
            a=5*(19+Rand(81));
            int tries=0;
            for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(used[Key(a,i,j)]>1&&Rand(++tries)==0){left=i;right=j;}
            if(tries>0)break;
        }
        int min=1000000,which=-1,swap=0,ties=0;
        int start=Rand(81);
        for(int h=0;h<81;h++){
            int b=5*(19+(h+start)%81);
            if(b==a)continue;
            int bits=0;
            for(int i=0;i<5;i++)if(v[a+i]!=v[b+i])bits|=1<<i;
            if((bits&(1<<left))==0||(bits&(1<<right))==0)continue;
            for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
                int q=100*(5*i+j);
                weights[i,j]= (used[q+10*v[a+i]+v[b+j]]>0?1:0)+(used[q+10*v[b+i]+v[a+j]]>0?1:0)
                     -(used[Key(a,i,j)]>1?1:0)-(used[Key(b,i,j)]>1?1:0);
            }
            int free=bits^(1<<left)^(1<<right);
            for(int part=free;;part=(part-1)&free){
                int m=part|(1<<left),delta=0,penalty=0;
                if((m&(m-1))!=0 && (bits^m)==(1<<right))m=1<<right;
                for(int i=0;i<5;i++){
                    if((m&(1<<i))!=0&&Math.Max(age[a+i],age[b+i])>t)penalty++;
                    for(int j=i+1;j<5;j++)if(((m>>i)^(m>>j))%2!=0&&(bits&(1<<i))!=0&&(bits&(1<<j))!=0)delta+=weights[i,j];
                }
                int score=delta*32+((cost+delta<best)?0:penalty*43);
                if(score<min||(score==min&&Rand(++ties)==0)){
                    if(score<min)ties=1;
                    min=score;which=b;swap=m;
                }
                if(part==0)break;
            }
        }
        if(which<0)throw new Exception();
        int b0=which;
        if((t%211==0&&cost>=best+3)||Rand(140)==0){swap=1<<Rand(5);b0=5*(19+Rand(81));}
        if(a==b0)return;
        for(int z=0;z<2;z++){
            for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(((swap>>i)^(swap>>j))%2!=0){
                int x=Key(a,i,j),y=Key(b0,i,j);
                if(z==0){if(--used[x]>0)cost--;if(--used[y]>0)cost--;}
                else{if(used[x]++>0)cost++;if(used[y]++>0)cost++;}
            }
            if(z==0)for(int i=0;i<5;i++)if((swap&(1<<i))!=0){
                int q=v[a+i];v[a+i]=v[b0+i];v[b0+i]=q;
                age[a+i]=age[b0+i]=t+4+Rand(6+stream*2);
            }
        }
        if(cost<best)Save();
    }
    public static void Run(int id,string start,string dir,int steps){
        var o=new Array48{seed=(uint)(4800037+id*212993),dest=dir,stream=id};
        o.Init(start);
        for(o.t=1;o.t<=steps&&o.best>0;o.t++){
            o.Step();
            if(o.t%250000==0){o.Save();Console.WriteLine("STEP48 "+id+" "+o.t+" "+o.best+" "+o.cost);}
        }
        o.Save();
    }
}
