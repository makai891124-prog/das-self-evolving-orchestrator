---
name: das-autonomous-evolution-loop
description: >-
  Runbook and self-healing protocol for operating, verifying, and advancing the
  DAS 24/7 autonomous cognitive-core self-evolution loop across public mathematics
  (goldbach.tech), theoretical physics (Physlib/AxQM), zero-import Lean 4.36.0
  core tools (das-mathpy-universal-toolkit), and local H-LoRA evolution. Use
  whenever starting an evolution cycle, checking or reviving the background
  daemon/watchdog, rotating research leases by CEV (zero points weight),
  recording problem-contour cards, or running gap-driven model consolidation.
---

# DAS Autonomous Cognitive-Core Self-Evolution Loop (SOP)

Use this runbook whenever waking for a scheduled autonomous cycle, resuming after a restart, or checking why the loop stalled.

## Step 1 — Verify & Self-Heal OS-Detached Daemon (Never Skip)

Run the idempotent health & self-healing script from `das-self-evolving-orchestrator`:

```powershell
powershell -ExecutionPolicy Bypass -File scripts/check_and_heal_loop.ps1
```

Confirm all four invariants:
1. OS-detached `autonomous_master_daemon.py` (`v3.4.0+`) is running (`WATCHDOG_HEALTHY` or `WATCHDOG_REVIVED`).
2. `state/autonomous_daemon_status.json` has `updated_utc` `< 300s` old, `worker.code_stale == false`, and `worker.best_adapter` equals the highest promoted `H-LoRA` checkpoint.
3. `state/health_alerts.json` reports `"healthy": true` (if false, fix the reported failure immediately before doing anything else).
4. Windows Scheduled Task `DAS-Autonomous-Evolution-Watchdog` is `Ready` (re-register via `scripts/start_autonomous_daemon.ps1 -RegisterScheduledTask -RegisterUserStartup` if missing).

## Step 2 — Refresh Zero-Points-Weight CEV Priority Queue

Never pick problems by leaderboard points (`points_weight == 0.0`). Refresh the cognitive-core queue and expansion blueprint:

```powershell
python -B -m orchestrator.gap_contour_transfer_engine
python -B -m orchestrator.capability_problem_capturer
```

Inspect `results/phase9_cev_priority_queue.json` (`ranked_queue[:5]`) and `results/phase9_cognitive_core_expansion_report.json` (`m27_expansion_blueprint`).
- If the active `goldbach.tech` lease is already marked `OBSTRUCTED_GAP` in `datasets/problem_contour_ledger_v1.jsonl`, verify proactive post-hour rotation is enabled (or create `state/rotate_now.flag` for immediate `--replace` handoff).

## Step 3 — Execute Dual Real-Problem Contact (Math + Theoretical Physics)

Select 1–2 top-CEV unmapped targets balancing **Theoretical Physics** (`physics-formal-work/physlib` or `AxQM`) and **Public Math** (`goldbach-work`, stretching `M24`/`M25`/`M26` or `M27+` blueprints):
- **Honesty contract**: NEVER write `True := by sorry` stubs or skip `#print axioms`.
- **Physics boundary**: Keep Mathlib/Physlib work strictly in `physics-formal-work/`; never modify `das-mathpy-universal-toolkit/lean/` with Mathlib imports; never touch CC-BY-NC No-AI `LeanPhysBench_v0.json`; never open unsolicited upstream PRs.
- **Math boundary**: Never push public branches or PRs to `goldbach-proofs`; use `goldbach_cli.py submit` only after 100% clean local Lean 4.36.0 + allowed-imports verification.

## Step 4 — Record Every Outcome (Success OR Failure) into `ProblemContourLedger`

Every real contact (`PROVED`, `REFUTED`, `PARTIAL_CONTOUR`, or `OBSTRUCTED_GAP`) MUST be ingested into `datasets/problem_contour_ledger_v1.jsonl` via `orchestrator.gap_contour_transfer_engine.append_contour_card` or `ingest_external_contour_receipt`, then verify SHA-256 chain integrity (`verify_ledger_integrity == valid: true`).

## Step 5 — Trigger Local Model & Toolkit Expansion

- **Toolkit expansion (`M27+`)**: When the ledger pressure points to a recurring gap, formalize a new zero-import, literal zero-axiom `[]` Lean 4.36.0 module in `das-mathpy-universal-toolkit/lean/`, register it in `M19_UnifiedFullMetaAudit.lean`, `structural_morphism_mapper.py`, and `agi_meta_orchestrator.py`, and re-verify with `lake env leanchecker --fresh M19_UnifiedFullMetaAudit`.
- **Wake-Sleep `H-LoRA` evolution**: When new verified proofs (`goldbach_delta >= 1` or `physics_delta >= 1`) or `>= 3` new contour cards accumulate, touch `state/trigger_cycle_now.flag` (and optionally `state/trigger_sleep_evolution.flag`) to wake Loop B immediately under `HardwareLeaseGovernor` with strict Zero-Self-Grading promotion (`0.0%` anchor drop, `0.0` poison rollback).

## Step 6 — Audit, Clean Hygiene & Open-Source Sync

Before closing a cycle:
1. Run `python -B -m unittest discover -s tests -v` in both `das-mathpy-universal-toolkit` and `das-self-evolving-orchestrator`.
2. Confirm `scan_repo_hygiene` returns `clean: true` (zero `.pyc`, zero secrets, zero hardcoded local user/drive paths).
3. Update `ledger/LATEST_AUTONOMOUS_AGENT_CYCLE.md` with exact verified metrics, commit cleanly, and push audited releases to the user's GitHub repositories.
