# Execute under PowerShell 7 from the project root. No network calls.
param(
  [Parameter(Mandatory)][string]$Destination,
  [ValidateSet('graph','near','extend','raw','all')][string]$Mode = 'near',
  [string]$SourceFile
)
$ErrorActionPreference = 'Stop'
$dir=(New-Item -Path $Destination -ItemType Directory -Force).FullName
if($Mode -in 'graph','all'){
    & pwsh -NoProfile -File "$PSScriptRoot/relay50.ps1" -Destination $dir -Floor 0 -Total 269 -Cap 1000
    if($LASTEXITCODE -ne 0) {throw 'Traversal incomplete'}
}
if($Mode -eq 'graph'){return}

# Reuse existing private enumerators through in-memory partial classes.
$j=Get-Content -Raw -LiteralPath "$PSScriptRoot/Jump49.cs"
$j=$j.Replace('public sealed class Jump49','public sealed partial class Jump49')
$j=$j.Replace('public sealed class OneMore49','public sealed partial class OneMore49')
$v=Get-Content -Raw -LiteralPath "$PSScriptRoot/Advance50.cs"
$begin=$v.IndexOf('public sealed partial class Jump49')
$a=$v.Substring($begin,$v.IndexOf('public sealed partial class OneMore49')-$begin)
# In the source coordinates the prescribed first column has not yet been imposed.
$u=$v.Substring($v.IndexOf('public sealed class Advance50 {'))
if(-not $u.Contains('wing[10*row]==s ? 1 : columns[row]&1022')){throw 'Unknown symbol generator'}
$u=$u.Replace('wing[10*row]==s ? 1 : columns[row]&1022','columns[row]')
$v=Get-Content -Raw -LiteralPath "$PSScriptRoot/relay50.ps1"
$begin=$v.IndexOf('public sealed partial class OneMore49')
$e=$v.Substring($begin,$v.IndexOf('    public static void Traverse(')-$begin)+'}'
$v=Get-Content -Raw -LiteralPath "$PSScriptRoot/Transit51.cs"
$c=$v.Substring($v.IndexOf('public sealed class Transit51'))
Add-Type -TypeDefinition (@($j,$a,$u,$e,$c) -join [Environment]::NewLine)

if($Mode -in 'near','all'){
    $walk=Get-Content -LiteralPath "$dir/walk.0.269.txt"
    if($walk[-1] -notmatch '^done '){throw 'Incomplete walk'}
    $records=foreach($line in $walk){
       if($line.StartsWith('state ')){
           $board=$line.Split(' ')
           foreach($i in 0,1,2){([string]$i)+$board[5+$i]}
       }
    }
    [Transit51]::Run([string[]]($records|Sort-Object -Unique),4,"$dir/near.txt")
}
if($Mode -in 'extend','all'){
    [OneMore49]::Test51("$dir/near.txt",10,"$dir/full.10.txt")
}
if($Mode -in 'raw','all'){
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $SourceFile).Hash -ne '04db7b4b17a2321b754b694b6b3f894dd5181808a4580dbd6b3a42587dfb488a') {throw 'Unexpected source'}
    $lines=Get-Content -LiteralPath $SourceFile -Encoding ascii
    $digits=foreach($first in 1,12,23){
        $square=$lines[$first..($first+9)] -join ''
        ($square.ToCharArray()|ForEach-Object {$square.IndexOf($_)}) -join ''
    }
    foreach($shape in '0.16.16','1.16.16','2.16.16','1.4.4','1.5.16'){
        $spec=[int[]]$shape.Split('.')
        [Jump49]::Anchor51([string[]]$digits,$spec[0],$spec[1],$spec[2],"$dir/a.$shape.txt")
    }
}
