<#
.SYNOPSIS
  Launch the 24/7 DAS Self-Healing Heartbeat & Autonomous AGI Self-Evolution Master Daemon.
  Zero hardcoded personal paths; safe to run manually or via Windows Task Scheduler.
#>
param(
  [string]$LeaseState = "",
  [string]$HeartbeatLog = "",
  [string]$ProofsRoot = "",
  [double]$CycleIntervalHours = 6.0,
  [int]$HeartbeatIntervalSec = 60,
  [switch]$EnableTier235B,
  [switch]$RegisterScheduledTask,
  [switch]$RegisterUserStartup
)

$ErrorActionPreference = "Stop"
$OrchRoot = Split-Path -Parent $PSScriptRoot
$PortRoot = Split-Path -Parent $OrchRoot
$GbWork = Join-Path $PortRoot "goldbach-work"

if (-not $LeaseState) { $LeaseState = Join-Path $OrchRoot "state\active_report_lease.json" }
if (-not $HeartbeatLog) { $HeartbeatLog = Join-Path $OrchRoot "state\heartbeat_daemon.log" }

$argList = @(
  "-B", "-m", "orchestrator.autonomous_master_daemon",
  "--lease-state", "`"$LeaseState`"",
  "--heartbeat-log", "`"$HeartbeatLog`"",
  "--heartbeat-interval", "$HeartbeatIntervalSec",
  "--cycle-interval-hours", "$CycleIntervalHours"
)
if (Test-Path $GbWork) { $argList += @("--goldbach-work", "`"$GbWork`"") }
if ($ProofsRoot -and (Test-Path $ProofsRoot)) { $argList += @("--proofs-root", "`"$ProofsRoot`"") }
if ($EnableTier235B) { $argList += "--enable-tier2-35b" }

if ($RegisterUserStartup) {
  $startupDir = [Environment]::GetFolderPath("Startup")
  $cmdPath = Join-Path $startupDir "DAS_Autonomous_SelfEvolving_AGI_Daemon.cmd"
  $pyExe = (Get-Command python).Source
  $cmdBody = "@echo off`r`ncd /d `"$OrchRoot`"`r`nstart /B `"`" `"$pyExe`" $($argList -join ' ')`r`n"
  Set-Content -Path $cmdPath -Value $cmdBody -Encoding ASCII
  Write-Host "Registered Zero-Elevation User Startup Launcher: $cmdPath"
  exit 0
}

if ($RegisterScheduledTask) {
  $pyExe = (Get-Command python).Source
  $action = New-ScheduledTaskAction -Execute $pyExe -Argument ($argList -join " ") -WorkingDirectory $OrchRoot
  $trigger = New-ScheduledTaskTrigger -AtLogOn
  $settings = New-ScheduledTaskSettingsSet -AllowStartIfOnBatteries -DontStopIfGoingOnBatteries -RestartCount 3 -RestartInterval (New-TimeSpan -Minutes 2) -ExecutionTimeLimit ([TimeSpan]::Zero)
  Register-ScheduledTask -TaskName "DAS-Autonomous-SelfEvolving-AGI-Daemon" -Action $action -Trigger $trigger -Settings $settings -Force | Out-Null
  Write-Host "Registered Windows Scheduled Task: DAS-Autonomous-SelfEvolving-AGI-Daemon"
  exit 0
}

Set-Location $OrchRoot
& python @($argList | ForEach-Object { $_.Trim('"') })
