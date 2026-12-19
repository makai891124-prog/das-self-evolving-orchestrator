<#
.SYNOPSIS
  One-command health check and self-healing verifier for the DAS Autonomous Evolution Loop.
  Invokes `watchdog_ensure_daemon.ps1`, validates scheduled task & status JSON, and prints a concise JSON summary.
#>
$ErrorActionPreference = "Stop"
$OrchRoot = Split-Path -Parent $PSScriptRoot
$Watchdog = Join-Path $PSScriptRoot "watchdog_ensure_daemon.ps1"

$task = Get-ScheduledTask -TaskName "DAS-Autonomous-Evolution-Watchdog" -ErrorAction SilentlyContinue
$taskState = if ($task) { "$($task.State)" } else { "MISSING" }
if ($task) {
  # Trigger via Windows Task Scheduler service so spawned daemon escapes any caller Job Object!
  Start-ScheduledTask -TaskName "DAS-Autonomous-Evolution-Watchdog" -ErrorAction SilentlyContinue
  Start-Sleep -Seconds 5
  $wdOut = "TRIGGERED_VIA_SCHEDULED_TASK"
} else {
  $wdOut = & powershell.exe -NoProfile -ExecutionPolicy Bypass -File $Watchdog
}

$statusPath = Join-Path $OrchRoot "state\autonomous_daemon_status.json"
$alertsPath = Join-Path $OrchRoot "state\health_alerts.json"

$summary = [ordered]@{
  watchdog_result = ($wdOut | Out-String).Trim()
  scheduled_task_state = $taskState
  daemon_version = $null
  pid = $null
  code_stale = $null
  best_adapter = $null
  heartbeat_lease_id = $null
  heartbeat_gap = $null
  heartbeat_bonus_points = $null
  elapsed_seconds = $null
  healthy = $null
  alerts_count = $null
}

if (Test-Path $statusPath) {
  $st = Get-Content -Path $statusPath -Raw -Encoding UTF8 | ConvertFrom-Json
  $summary.daemon_version = $st.worker.daemon_version
  $summary.pid = $st.worker.pid
  $summary.code_stale = $st.worker.code_stale
  $summary.best_adapter = $st.worker.best_adapter
  $summary.heartbeat_lease_id = $st.heartbeat.lease_id
  $summary.heartbeat_gap = $st.heartbeat.gap
  $summary.heartbeat_bonus_points = $st.heartbeat.heartbeat_bonus_points
  $summary.elapsed_seconds = $st.heartbeat.elapsed_seconds
}
if (Test-Path $alertsPath) {
  $al = Get-Content -Path $alertsPath -Raw -Encoding UTF8 | ConvertFrom-Json
  $summary.healthy = $al.healthy
  $summary.alerts_count = @($al.alerts).Count
}

$summary | ConvertTo-Json -Depth 4
