param([string]$InputGraph, [string]$OutputGraph)
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'MateCheck.cs') -CompilerOptions '/optimize'
$graph=Get-Content -LiteralPath $InputGraph -Raw | ConvertFrom-Json
if ($graph.profile.Count -ne 1840 -or $graph.squares.Count -ne 2354){throw 'unexpected seed graph'}
for ($i=0; $i -lt $graph.profile.Count; $i++){
    $a=[MateCheck]::new(($graph.squares[$i] -join ''))
    $b=$graph.profile[$i]
    $expected=@(foreach($j in $b.adjacent){$graph.squares[$j] -join ''})
    if($a.Lines -ne $b.lines -or $a.Mates.Count -ne $expected.Count -or (($a.Mates | Sort-Object) -join ' ') -ne (($expected | Sort-Object) -join ' ')){throw "mismatch on $i"}
}
$qs=[System.Collections.Generic.List[string]]::new()
$ds=[System.Collections.Generic.List[int]]::new()
foreach ($sq in $graph.squares){$qs.Add(($sq -join ''));$ds.Add(20)}
$links=[System.Collections.Generic.List[object]]::new()
for($i=$graph.profile.Count;$i -lt $qs.Count -and $ds[$i] -le 23 -and $i -lt 7200;$i++){
  $res=[MateCheck]::new($qs[$i])
  $edges=[System.Collections.Generic.List[int]]::new()
  foreach($m in $res.Mates){
    if(-not $qs.Contains($m)){$qs.Add($m);$ds.Add($ds[$i]+1)}
    $edges.Add($qs.IndexOf($m))
  }
  $links.Add([ordered]@{depth=$ds[$i];lines=$res.Lines;adjacent=$edges})
  if($i%100 -eq 0){ Write-Output "$i,$($qs.count),$($ds[$i])"}
}
[ordered]@{digits=$qs;new=$links} | ConvertTo-Json -Depth 6 -Compress | Set-Content -LiteralPath $OutputGraph -Encoding utf8
Write-Output "$i,$($qs.count)"
