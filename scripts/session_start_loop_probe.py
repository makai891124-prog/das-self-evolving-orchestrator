"""SessionStart Lifecycle Hook Probe for Antigravity (.agents/hooks.json).

Executes in < 150ms when any new conversation starts inside `das-self-evolving-orchestrator`.
Checks:
  1. Live OS-detached daemon PID (`state/daemon.pid`) and status freshness (`state/autonomous_daemon_status.json`);
  2. Code staleness (`code_stale`) and explicit health alerts (`state/health_alerts.json`);
  3. Highest promoted H-LoRA adapter and live Problem-Contour Ledger + CEV Top-3 queue.

Outputs strict Antigravity protojson `SessionStart` payload (`{"injectSteps": [...]}`) so the
agent structurally CANNOT forget to verify or heal the autonomous evolution loop on session start.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List


def _pid_is_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    if os.name == "nt":
        try:
            proc = subprocess.run(
                ["tasklist", "/FI", f"PID eq {pid}", "/FO", "CSV", "/NH"],
                capture_output=True,
                text=True,
                timeout=3,
            )
            return f'"{pid}"' in (proc.stdout or "")
        except Exception:
            return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def build_session_start_probe_payload(orchestrator_root: Path) -> Dict[str, Any]:
    """Inspect live loop state and return a strict protojson SessionStart hook result."""
    state_dir = orchestrator_root / "state"
    status_path = state_dir / "autonomous_daemon_status.json"
    alerts_path = state_dir / "health_alerts.json"
    pid_path = state_dir / "daemon.pid"
    ledger_path = orchestrator_root / "datasets" / "problem_contour_ledger_v1.jsonl"
    cev_path = orchestrator_root / "results" / "phase9_cev_priority_queue.json"

    issues: List[str] = []
    daemon_line = "Daemon: UNKNOWN"
    hb_line = "Heartbeat: UNKNOWN"
    cev_line = "CEV Top-3: unavailable"

    pid_val = 0
    if pid_path.is_file():
        try:
            pid_val = int(pid_path.read_text(encoding="utf-8").strip())
        except Exception:
            pid_val = 0

    if status_path.is_file():
        try:
            st = json.loads(status_path.read_text(encoding="utf-8"))
            w = st.get("worker", {})
            hb = st.get("heartbeat", {})
            pid_val = pid_val or int(w.get("pid", 0))
            alive = _pid_is_alive(pid_val)
            ver = w.get("daemon_version", "legacy")
            phase = w.get("current_phase", "unknown")
            adapter = w.get("best_adapter", "unknown")
            stale_code = bool(w.get("code_stale", False))

            upd_str = st.get("updated_utc")
            age_s = -1
            if upd_str:
                upd_dt = datetime.fromisoformat(upd_str.replace("Z", "+00:00"))
                age_s = int((datetime.now(timezone.utc) - upd_dt).total_seconds())

            daemon_line = (
                f"Daemon v{ver} PID={pid_val} alive={alive} phase={phase} "
                f"age={age_s}s code_stale={stale_code} adapter={adapter}"
            )
            if not alive:
                issues.append("DAEMON_NOT_RUNNING")
            if age_s > 300:
                issues.append(f"STATUS_STALE_{age_s}s")
            if stale_code:
                issues.append("CODE_FINGERPRINT_STALE")

            hb_line = (
                f"Heartbeat: lease={hb.get('lease_id')} gap={hb.get('gap')} "
                f"elapsed={hb.get('elapsed_seconds', 0)}s bonus={hb.get('heartbeat_bonus_points', 0)} "
                f"last={hb.get('last_action')}"
            )
        except Exception as exc:
            issues.append(f"STATUS_READ_ERR:{type(exc).__name__}")
    else:
        issues.append("STATUS_JSON_MISSING")

    if alerts_path.is_file():
        try:
            al = json.loads(alerts_path.read_text(encoding="utf-8"))
            if not al.get("healthy", True):
                for a in al.get("alerts", []):
                    issues.append(f"ALERT:{a.get('code')}")
        except Exception:
            pass

    cards_cnt = 0
    if ledger_path.is_file():
        try:
            cards_cnt = sum(1 for ln in ledger_path.read_text(encoding="utf-8").splitlines() if ln.strip())
        except Exception:
            pass

    if cev_path.is_file():
        try:
            cev = json.loads(cev_path.read_text(encoding="utf-8"))
            top3 = [
                f"{x['problem_id']}({x['domain']},{x['best_flagship_core']},{x['cev_score']})"
                for x in cev.get("ranked_queue", [])[:3]
            ]
            cev_line = f"CEV Top-3 (points_weight=0.0, ledger={cards_cnt} cards): " + " | ".join(top3)
        except Exception:
            pass

    action_hint = (
        "ACTION REQUIRED: Run `powershell -ExecutionPolicy Bypass -File scripts/check_and_heal_loop.ps1` immediately! "
        f"Issues={issues}"
        if issues
        else "STATUS: HEALTHY (auto-loop active; follow AGENTS.md & `das-autonomous-evolution-loop` skill)."
    )
    msg = (
        "[DAS Autonomous Evolution Loop — SessionStart Health Probe]\n"
        f"- {daemon_line}\n"
        f"- {hb_line}\n"
        f"- {cev_line}\n"
        f"- {action_hint}"
    )
    return {
        "injectSteps": [
            {
                "systemMessage": {
                    "systemMessage": msg,
                }
            }
        ]
    }


def main() -> int:
    # Drain stdin cleanly if invoked by Antigravity hook runner
    try:
        if not sys.stdin.isatty():
            _ = sys.stdin.read()
    except Exception:
        pass
    orch_root = Path(__file__).resolve().parents[1]
    payload = build_session_start_probe_payload(orch_root)
    sys.stdout.write(json.dumps(payload, ensure_ascii=False) + "\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
