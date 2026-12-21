param([string]$Report)
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'CommonLines.cs') -CompilerOptions '/optimize'
$profile=Get-Content -LiteralPath (Join-Path $PSScriptRoot 'squares.tsv')
$q=@(foreach ($line in $profile) { $line.Substring(0,100) })
$edges=foreach($i in 0..($profile.Count-1)){
 foreach($j in [int[]]@(($profile[$i] -split '\s+') | Select-Object -Skip 1)){
   if($j -gt $i){
      $a=[CommonLines]::Profile($q[$i],$q[$j])
      "$i,$j,$($a[10])"
   }
 }
}
$edges | Set-Content -LiteralPath $Report -Encoding ascii
$edges.Count
