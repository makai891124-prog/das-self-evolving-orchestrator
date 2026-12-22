# Run at the project root. The audit uses a separate row-permutation solver.
param(
    [Parameter(Mandatory)][string]$Destination,
    [int]$Floor = 0,
    [int]$Total = 270,
    [int]$Cap = 150,
    [switch]$Audit
)
$ErrorActionPreference='Stop'
if($Floor -lt 0 -or $Floor -gt 90 -or $Total -lt 0 -or $Total -gt 271 -or $Cap -lt 1) { throw 'Invalid traversal bounds' }
$dir=(New-Item -ItemType Directory -Path $Destination -Force).FullName
$Walk="$dir/walk.$Floor.$Total.txt"
$base=Get-Content -Raw -LiteralPath 'horizon10/Jump49.cs'
$patch=@'
public sealed partial class OneMore49 {
    readonly List<string> exit=new List<string>();
    int[] values=new int[100];
    void Branch(int k,int a,int b,int sum,ulong lo,ulong hi) {
      ++nodes;
      if(k==10){
        for(int i=0;i<100;i++)
          for(int s=0;s<10;s++)
            if(!choice[s].Disjoint(new Line().Add(i).lo,new Line().Add(i).hi))values[i]=order[s];
        exit.Add(String.Concat(values));return;
      }
      int reserve=0;
      for(int j=9;j>k;j--){
        bool ok=false;
        foreach(var q in candidates[j]){
          if(q.x+q.y+reserve>sum)return;
          if(q.x<=a&&q.y<=b&&q.Disjoint(lo,hi)){
             reserve+=q.x+q.y;ok=true;break;
          }
        }
        if(!ok)return;
      }
      foreach(var q in candidates[k]){
         if(q.x+q.y+reserve>sum)break;
         if(q.x>a||q.y>b||!q.Disjoint(lo,hi))continue;
         choice[k]=q;
         Branch(k+1,a-q.x,b-q.y,Math.Min(sum,a+b)-q.x-q.y,lo|q.lo,hi|q.hi);
      }
    }
    static int Score(string a,string b) => Enumerable.Range(0,100).Select(i=>10*(a[i]-'0')+(b[i]-'0')).Distinct().Count();
    static string Describe(string[] input)=>Score(input[0],input[1])+" "+Score(input[0],input[2])+" "+Score(input[1],input[2]);
    static List<string> Complete(string[] input,int axis,int limit,int sum,out long visits){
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
      m.Branch(0,limit,limit,sum,0,0);
      visits=m.nodes;
      return m.exit;
    }
    public static void Traverse(string[] start,int floor,int total,string path,int cap) {
      using(var log=new StreamWriter(path)){
        log.AutoFlush=true;
        var groups=new Dictionary<string,int>();
        var states=new List<string[]>{start};
        var ids=new Dictionary<string,int>{{String.Concat(start),0}};
        int count=0;
        long visits=0;
        for(int i=0;i<states.Count;i++){
          var state=states[i];
          log.WriteLine("state "+i+" "+Describe(state)+" "+String.Join(" ",state));
          Console.WriteLine("state "+i+" "+Describe(state)+" "+states.Count+" "+count);
          for(int axis=0;axis<3;axis++){
            string a=state[(axis+1)%3],b=state[(axis+2)%3];
            string key=axis+a+b;
            if(groups.ContainsKey(key))continue;
            if(count==cap){log.WriteLine("incomplete");return;}
            int f=Score(a,b);
            var values=Complete(state,axis,100-floor,Math.Min(200-2*floor,200+f-total),out var cost);
            visits+=cost;
            var group=new List<int>();
            foreach(var v in values){
              var q=(string[])state.Clone();
              q[axis]=v;
              string candidate=String.Concat(q);
              if(!ids.TryGetValue(candidate,out int j)){
                j=states.Count;
                ids.Add(candidate,j);
                states.Add(q);
                if(Score(q[0],q[1])>=90&&Score(q[0],q[2])>=90&&Score(q[1],q[2])>=90){
                   Console.WriteLine("balanced "+j+" "+Describe(q));
                   log.WriteLine("balanced "+j+" "+Describe(q)+" "+candidate);
                }
              }
              group.Add(j);
            }
            if(!group.Contains(i))throw new InvalidDataException();
            groups[key]=count++;
            group.Sort();
            log.WriteLine("group "+axis+" "+cost+" "+String.Join(" ",group));
          }
        }
        string result="done "+states.Count+" "+count+" "+visits;
        Console.WriteLine(result);
        log.WriteLine(result);
      }
    }
}
'@
Add-Type -TypeDefinition ($base.Replace('public sealed class OneMore49','public sealed partial class OneMore49')+[Environment]::NewLine+$patch)
$inputData=Get-Content -Raw -LiteralPath 'horizon10/advance50.json' | ConvertFrom-Json
[OneMore49]::Traverse([string[]]$inputData.start,$Floor,$Total,$Walk,$Cap)
if ((Get-Content -LiteralPath $Walk -Tail 1) -notmatch '^done ') { throw 'Incomplete traversal' }
if($Audit) {
    $OutputFile="$dir/verify.$Floor.$Total.txt"
    $src=Get-Content -Raw -LiteralPath 'horizon10/Advance50.cs'
    $source=$src.Substring(0,$src.IndexOf('// Reuse the enumerators')) + $src.Substring($src.IndexOf('public sealed class Audit50'),$src.IndexOf('public sealed class Advance50 {')-$src.IndexOf('public sealed class Audit50'))
    $source=$source.Replace('int y,BigInteger used','int y,int sum,BigInteger used')
    $source=$source.Replace('left=x+y-prefix','left=sum-prefix')
    $source=$source.Replace('y-candidate.y,used','y-candidate.y,sum-candidate.x-candidate.y,used')
    $source=$source.Replace('Count(string[] input,int axis)','Count(string[] input,int axis,int limit,int budget)')
    $source=$source.Replace('Visit(0,10,10,BigInteger.Zero)','Visit(0,limit,limit,budget,BigInteger.Zero)')
    if($source -notmatch 'int sum,BigInteger used' -or $source -notmatch 'left=sum-prefix' -or $source -notmatch 'sum-candidate.x-candidate.y') {throw 'Unexpected source'}
    Add-Type -TypeDefinition $source
    $records=Get-Content -LiteralPath $Walk
    if ($records[-1] -notmatch '^done '){throw 'Incomplete parent traversal'}
    $n=0
    foreach ($line in $records) {
        $fields=$line.Split(' ')
        if ($fields[0] -eq 'state') {
            $inputGrids=[string[]]$fields[5..7]
            $scores=[int[]]$fields[2..4]
        }
        if ($fields[0] -eq 'group') {
            $axis=[int]$fields[1]
            $fixed=$scores[2-$axis]
            $count=[Audit50]::Count($inputGrids,$axis,(100-$Floor),(200+$fixed-$Total))
            if ($count -ne $fields.Length-3) {throw "Mismatch at $n"}
            $n++
            Write-Host $n $count
        }
    }
    if ($n -ne [int]$records[-1].Split(' ')[2]) { throw 'Group count mismatch' }
    "verified $n" | Set-Content -LiteralPath $OutputFile -Encoding utf8
}
