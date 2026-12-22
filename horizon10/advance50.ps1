# Run under PowerShell 7. The full scan expects the unmodified Wanless input.
param(
    [Parameter(Mandatory)][string] $Destination,
    [string] $SourceFile,
    [ValidateSet('local','scan','isolation','frozen','all')][string] $Mode = 'local'
)
$ErrorActionPreference = 'Stop'
$dir = (New-Item -ItemType Directory -Path $Destination -Force).FullName
$prior = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'Jump49.cs')
$prior = $prior.Replace('public sealed class Jump49', 'public sealed partial class Jump49')
$prior = $prior.Replace('public sealed class OneMore49', 'public sealed partial class OneMore49')
$new = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'Advance50.cs')
# Both sources import the same five namespaces.
$new = $new.Substring($new.IndexOf('// Reuse the enumerators'))
Add-Type -TypeDefinition ($prior + [Environment]::NewLine + $new)
if ($Mode -in 'isolation','all') {
    $receipt = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'advance50.json') | ConvertFrom-Json
    $counts = foreach ($i in 0,1,2) { [Audit50]::Count([string[]]$receipt.start,$i) }
    $counts | Set-Content -Encoding utf8 -LiteralPath "$dir/independent.txt"
    if (($counts -join ',') -ne '1,1,1') { throw 'Isolation mismatch' }
}
if ($Mode -in 'local','all') {
    $receipt = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'advance50.json') | ConvertFrom-Json
    $gs = [string[]]$receipt.start
    $counts = foreach ($i in 0,1,2) { [OneMore49]::Free50($gs,$i) }
    $counts | Set-Content -Encoding utf8 -LiteralPath "$dir/new.free.txt"
    foreach ($i in 0,1,2) { [Advance50]::Pair($gs,$i,6,6,"$dir/new.$i.6.6.txt") }
}
if ($Mode -in 'scan','frozen','all') {
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $SourceFile).Hash -ne '04db7b4b17a2321b754b694b6b3f894dd5181808a4580dbd6b3a42587dfb488a') {
        throw 'Unexpected source file.'
    }
    $lines = Get-Content -LiteralPath $SourceFile -Encoding ascii
    $digits = foreach ($first in 1,12,23) {
        $square = $lines[$first..($first+9)] -join ''
        ($square.ToCharArray() | ForEach-Object { $square.IndexOf($_) }) -join ''
    }
    if ($Mode -in 'frozen','all') {
        foreach($shape in '13,0,9','14,0,8','14,0,9') {
            [Jump49]::Sweep50([string[]]$digits,2,[int[]]($shape -split ','),10,"$dir/sweep2.10.$shape.txt")
        }
    }
    if ($Mode -in 'scan','all') {
        foreach($k in 12,13,14) {
            [Jump49]::Sweep50([string[]]$digits,2,[int[]]@($k,$k,$k),10,"$dir/sweep2.10.$k,$k,$k.txt")
        }
    }
}
