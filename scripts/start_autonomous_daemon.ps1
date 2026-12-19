<#
.SYNOPSIS
  Launch the 24/7 DAS Self-Healing Heartbeat & Autonomous AGI Self-Evolution Master Daemon (v3.4.0).
  Supports true OS-detached execution (`-Detached`), clean replacement (`-StopExisting`),
  Windows 15-minute Watchdog Scheduled Task registration, and zero-elevation User Startup fallback.
  Zero hardcoded personal paths.
#>
param(
  [string]$LeaseState = "",
  [string]$HeartbeatLog = "",
  [string]$ProofsRoot = "",
  [double]$CycleIntervalHours = 1.0,
  [int]$HeartbeatIntervalSec = 60,
  [switch]$EnableTier235B,
  [switch]$Detached,
  [switch]$StopExisting,
  [switch]$RegisterScheduledTask,
  [switch]$RegisterUserStartup
)

$ErrorActionPreference = "Stop"
$OrchRoot = Split-Path -Parent $PSScriptRoot
$PortRoot = Split-Path -Parent $OrchRoot
$GbWork = Join-Path $PortRoot "goldbach-work"

if (-not $LeaseState) { $LeaseState = Join-Path $OrchRoot "state\active_report_lease.json" }
if (-not $HeartbeatLog) { $HeartbeatLog = Join-Path $OrchRoot "state\heartbeat_daemon.log" }

$pyExe = (Get-Command python).Source
$rawArgs = @(
  "-B", "-m", "orchestrator.autonomous_master_daemon",
  "--lease-state", $LeaseState,
  "--heartbeat-log", $HeartbeatLog,
  "--heartbeat-interval", "$HeartbeatIntervalSec",
  "--cycle-interval-hours", "$CycleIntervalHours"
)
if (Test-Path $GbWork) { $rawArgs += @("--goldbach-work", $GbWork) }
if ($ProofsRoot -and (Test-Path $ProofsRoot)) { $rawArgs += @("--proofs-root", $ProofsRoot) }
if ($EnableTier235B) { $rawArgs += "--enable-tier2-35b" }

$quotedArgs = ($rawArgs | ForEach-Object { if ($_ -match '\s') { "`"$_`"" } else { $_ } }) -join " "

if ($StopExisting) {
  $existing = Get-CimInstance Win32_Process -Filter "Name like 'python%'" -ErrorAction SilentlyContinue |
    Where-Object { $_.CommandLine -like "*orchestrator.autonomous_master_daemon*" }
  foreach ($p in $existing) {
    try {
      Stop-Process -Id $p.ProcessId -Force -ErrorAction SilentlyContinue
      Write-Host "Stopped previous daemon PID=$($p.ProcessId)"
    } catch {}
  }
  Start-Sleep -Milliseconds 600
}

if ($RegisterUserStartup) {
  $startupDir = [Environment]::GetFolderPath("Startup")
  $cmdPath = Join-Path $startupDir "DAS_Autonomous_SelfEvolving_AGI_Daemon.cmd"
  $watchdogPs = Join-Path $PSScriptRoot "watchdog_ensure_daemon.ps1"
  $cmdBody = "@echo off`r`npowershell.exe -NoProfile -WindowStyle Hidden -ExecutionPolicy Bypass -File `"$watchdogPs`"`r`n"
  Set-Content -Path $cmdPath -Value $cmdBody -Encoding ASCII
  Write-Host "Registered Zero-Elevation User Startup Watchdog Launcher: $cmdPath"
  if (-not $Detached -and -not $RegisterScheduledTask) { exit 0 }
}

if ($RegisterScheduledTask) {
  $watchdogPs = Join-Path $PSScriptRoot "watchdog_ensure_daemon.ps1"
  $taskName = "DAS-Autonomous-Evolution-Watchdog"
  $psExe = (Get-Command powershell.exe).Source
  $taskArgs = "-NoProfile -WindowStyle Hidden -ExecutionPolicy Bypass -File `"$watchdogPs`""
  try {
    $action = New-ScheduledTaskAction -Execute $psExe -Argument $taskArgs -WorkingDirectory $OrchRoot
    $tLogon = New-ScheduledTaskTrigger -AtLogOn
    $tRepeat = New-ScheduledTaskTrigger -Once -At (Get-Date).AddMinutes(1) -RepetitionInterval (New-TimeSpan -Minutes 15)
    $settings = New-ScheduledTaskSettingsSet -AllowStartIfOnBatteries -DontStopIfGoingOnBatteries -MultipleInstances IgnoreNew -StartWhenAvailable -ExecutionTimeLimit (New-TimeSpan -Minutes 5)
    Register-ScheduledTask -TaskName $taskName -Action $action -Trigger @($tLogon, $tRepeat) -Settings $settings -Force | Out-Null
    Write-Host "Registered Windows Scheduled Task (15-min + AtLogOn Watchdog): $taskName"
  } catch {
    # Non-elevated fallback via user-scoped schtasks
    & schtasks.exe /Create /F /SC MINUTE /MO 15 /TN $taskName /TR "`"$psExe`" $taskArgs" | Out-Null
    Write-Host "Registered User-Scoped schtasks 15-min Watchdog: $taskName"
  }
  if (-not $Detached) { exit 0 }
}

if ($Detached) {
  $stateDir = Join-Path $OrchRoot "state"
  if (-not (Test-Path $stateDir)) { New-Item -ItemType Directory -Path $stateDir -Force | Out-Null }
  $errLog = Join-Path $stateDir "daemon_stderr.log"
  $outLog = Join-Path $stateDir "daemon_stdout.log"
  $proc = Start-Process -FilePath $pyExe -ArgumentList $quotedArgs -WorkingDirectory $OrchRoot -WindowStyle Hidden -RedirectStandardError $errLog -RedirectStandardOutput $outLog -PassThru
  Write-Host "Launched OS-Detached DAS Master Daemon v3.4.0 (PID=$($proc.Id), interval=${CycleIntervalHours}h)"
  exit 0
}

Set-Location $OrchRoot
& $pyExe @rawArgs
