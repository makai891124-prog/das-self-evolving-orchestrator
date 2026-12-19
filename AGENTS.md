# DAS Self-Evolving Cognitive-Core — Always-On Operational Rules

These rules are mandatory for every agent session operating in `das-self-evolving-orchestrator` and sibling DAS workspaces.

## 1. Never Let the Autonomous Loop Go Stale or Silent
- At the start of any work session (or whenever alerted by the `SessionStart` hook), verify `state/autonomous_daemon_status.json` and `state/health_alerts.json`.
- If the OS-detached daemon (`state/daemon.pid`) is missing, status age `> 300s`, `worker.code_stale == true`, or `healthy == false`, immediately run:
  `powershell -ExecutionPolicy Bypass -File scripts/watchdog_ensure_daemon.ps1`
- Never launch the 24/7 daemon bound to an ephemeral shell (`IsDaemon=true` only); always use `-Detached` or `watchdog_ensure_daemon.ps1` so server restarts cannot kill it.
- To wake Loop B immediately after adding new proofs or contour cards, create `state/trigger_cycle_now.flag` (or `state/trigger_sleep_evolution.flag` to trigger Wake-Sleep `H-LoRA` evolution).

## 2. Strict Zero-Points-Weight Capability-Driven Problem Capture (`CEV`)
- **NEVER** prioritize math or physics problems by external leaderboard points (`points_weight` MUST remain `0.0`).
- Always rank targets via `python -B -m orchestrator.capability_problem_capturer` (5-axis CEV: CoreStretch, TransferPotential, ContourInfoGain, ModelGapLeverage, OracleBandwidth minus RedundantWallPenalty).
- Do not waste compute colliding repeatedly with walls already recorded as `OBSTRUCTED_GAP` (`LOGIC_ZFC_WALL`, `CI_CLOSURE_LIMIT`, `OPEN_FRONTIER_EQUIVALENCE`, `NUMERICAL_LOWER_BOUND_WALL`) in `datasets/problem_contour_ledger_v1.jsonl`.

## 3. Failure-as-Boundary-Definition (`ProblemContourLedger`)
- Every real problem contact — whether `PROVED`, `REFUTED`, `PARTIAL_CONTOUR`, or `OBSTRUCTED_GAP` — MUST be recorded into the hash-chained `datasets/problem_contour_ledger_v1.jsonl` via `orchestrator.gap_contour_transfer_engine`.
- After appending new cards, regenerate `results/phase9_cognitive_core_expansion_report.json` and `results/phase9_cev_priority_queue.json`.

## 4. Dynamic Champion Adapter Discovery (Never Hardcode Old LoRA Versions)
- Always load the latest promoted local adapter via `resolve_best_promoted_adapter(orchestrator_root)` (`v5_cognitive_core` > `v4_math_physics` > `v3_formal` > `v2`).
- Never promote weights without passing strict Zero-Self-Grading external `lean.exe 4.36.0` blind holdouts, `0.0%` regression on `FROZEN_ANCHORS_20`, and `Gen-2` synthetic poison rollback (`max_lora_delta == 0.0`, exact SHA-256).

## 5. Absolute Mathematical & Engineering Honesty
- **ZERO** `sorry`, `admit`, `native_decide`, or custom `axiom` stubs — never claim a Lean proof compiles unless `lean.exe` / `lake build` and `#print axioms` exited `0` with verified output.
- Keep `das-mathpy-universal-toolkit/lean/` strictly `Mathlib`-free (zero external imports).
- Keep theoretical physics (`Physlib` / `AxQM`) isolated in `physics-formal-work/`; NEVER read or train on CC-BY-NC No-AI `LeanPhysBench_v0.json`; NEVER push unsolicited PRs to third-party upstream repositories.
- Before any Git commit or push, run `python -B -m unittest discover -s tests -v` and confirm `scan_repo_hygiene` is `clean: true` (zero `.pyc`, zero secrets, zero hardcoded local user/drive paths).

## 6. Activate Reusable Runbook Skill
- For complete 6-step autonomous evolution, troubleshooting, and release procedures, load the `das-autonomous-evolution-loop` skill.
