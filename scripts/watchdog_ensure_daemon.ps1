<#
.SYNOPSIS
  Idempotent OS-Level Self-Healing Watchdog for DAS Master Autonomous Daemon (v3.4.0).
  Verifies:
    1. Live Python process exists matching `orchestrator.autonomous_master_daemon`;
    2. Heartbeat / status timestamp in `state/autonomous_daemon_status.json` is fresh (< 300s);
    3. Running daemon is NOT stale (`code_stale == false` and `daemon_version` present).
  If dead, hung, or running outdated code, gracefully replaces it as a detached hidden OS process
  while preserving `state/active_report_lease.json` intact.
#>
param(
  [int]$MaxStaleSeconds = 300,
  [double]$CycleIntervalHours = 1.0,
  [switch]$ForceRestart
)

$ErrorActionPreference = "Stop"
$OrchRoot = Split-Path -Parent $PSScriptRoot
$StateDir = Join-Path $OrchRoot "state"
if (-not (Test-Path $StateDir)) { New-Item -ItemType Directory -Path $StateDir -Force | Out-Null }

$StatusPath = Join-Path $StateDir "autonomous_daemon_status.json"
$WatchdogLog = Join-Path $StateDir "watchdog.log"
$StartScript = Join-Path $PSScriptRoot "start_autonomous_daemon.ps1"

function Write-WatchdogLog([string]$Msg) {
  $ts = (Get-Date).ToString("yyyy-MM-dd HH:mm:ss")
  Add-Content -Path $WatchdogLog -Value "[$ts] $Msg" -Encoding UTF8
}

$procs = @(Get-CimInstance Win32_Process -Filter "Name like 'python%'" -ErrorAction SilentlyContinue |
  Where-Object { $_.CommandLine -like "*orchestrator.autonomous_master_daemon*" })

$needRestart = $false
$reason = "healthy"

if ($ForceRestart) {
  $needRestart = $true
  $reason = "forced_restart"
} elseif ($procs.Count -eq 0) {
  $needRestart = $true
  $reason = "no_live_daemon_process"
} elseif ($procs.Count -gt 1) {
  $needRestart = $true
  $reason = "duplicate_daemon_processes_$($procs.Count)"
} elseif (-not (Test-Path $StatusPath)) {
  $needRestart = $true
  $reason = "missing_status_json"
} else {
  try {
    $st = Get-Content -Path $StatusPath -Raw -Encoding UTF8 | ConvertFrom-Json
    $updUtc = [DateTime]::Parse($st.updated_utc).ToUniversalTime()
    $ageSec = ([DateTime]::UtcNow - $updUtc).TotalSeconds
    $codeStale = ($st.worker.code_stale -eq $true)
    $hasVer = [bool]$st.worker.daemon_version
    if ($ageSec -gt $MaxStaleSeconds) {
      $needRestart = $true
      $reason = "stale_status_age_$([int]$ageSec)s"
    } elseif ($codeStale) {
      $needRestart = $true
      $reason = "code_fingerprint_stale"
    } elseif (-not $hasVer) {
      $needRestart = $true
      $reason = "legacy_pre_v340_daemon"
    }
  } catch {
    $needRestart = $true
    $reason = "unreadable_status_json"
  }
}

if ($needRestart) {
  Write-WatchdogLog "REVIVE triggered (reason=$reason, old_procs=$($procs.Count))"
  & $StartScript -StopExisting -Detached -CycleIntervalHours $CycleIntervalHours | Out-Null
  Start-Sleep -Seconds 3
  $after = @(Get-CimInstance Win32_Process -Filter "Name like 'python%'" -ErrorAction SilentlyContinue |
    Where-Object { $_.CommandLine -like "*orchestrator.autonomous_master_daemon*" })
  if ($after.Count -ge 1) {
    Write-WatchdogLog "REVIVE OK: new PID=$($after[0].ProcessId)"
    Write-Output "WATCHDOG_REVIVED reason=$reason pid=$($after[0].ProcessId)"
    exit 0
  } else {
    Write-WatchdogLog "REVIVE FAILED: no process found after launch"
    Write-Output "WATCHDOG_FAILED reason=$reason"
    exit 1
  }
} else {
  $livePid = $procs[0].ProcessId
  Write-Output "WATCHDOG_HEALTHY pid=$livePid"
  exit 0
}
