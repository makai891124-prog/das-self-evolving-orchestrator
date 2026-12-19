"""24/7 Six-Hour Autonomous Self-Evolution Cycle Runner.

Orchestrates the 18-repository DAS/COTG portfolio in four hardware-governed sub-phases:
  1. Preflight Health, Hardware Sensor & Portfolio Quarantine Audit (`idle_cpu_audit`)
  2. Sibling Fast-Invariant Regression Sweep (`COTG`, `das-autoevolve-agi`, `das-unified-ql-agi`)
  3. Local-First Frontier Sprint (`code_maintenance` Čech loop + `lean4_zero_axiom` kernel loop,
     escalating to `PENDING_TEACHER_ESCALATION` only after 3 consecutive local stalls)
  4. Wake-Sleep Readiness Assessment & Tamper-Evident Hash-Chained Cycle Receipt + Briefing
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from orchestrator.evolution_ledger import DEFAULT_MAX_TEACHER_QUOTA_PER_CYCLE, EvolutionLedger
from orchestrator.hardware_lease_governor import HardwareLeaseGovernor
from orchestrator.portfolio_registry import resolve_portfolio_root, scan_portfolio_health
from orchestrator.verifiers_and_harnesses import scan_repo_hygiene


_LOOPBACK_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))


def probe_loopback_llm_endpoints(timeout_sec: float = 1.2) -> Dict[str, bool]:
    """Probe strictly local loopback (`127.0.0.1`) LLM servers without external network traffic."""
    endpoints = {
        "qwen4_hyperstream_35b_8789": "http://127.0.0.1:8789/v1/models",
        "ollama_local_7b_11434": "http://127.0.0.1:11434/api/tags",
        "rust_live_7b_8788": "http://127.0.0.1:8788/health",
    }
    status: Dict[str, bool] = {}
    for label, url in endpoints.items():
        try:
            req = urllib.request.Request(url, method="GET")
            with _LOOPBACK_OPENER.open(req, timeout=timeout_sec) as resp:
                status[label] = 200 <= resp.status < 300
        except Exception:
            status[label] = False
    return status


def query_loopback_openai_chat(port: int, system_prompt: str, user_prompt: str, max_tokens: int = 768) -> Optional[str]:
    """Query local loopback OpenAI-compatible server (`127.0.0.1:<port>`) with deterministic temperature=0."""
    url = f"http://127.0.0.1:{port}/v1/chat/completions"
    body = json.dumps(
        {
            "model": "qwen4-hyperstream",
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_prompt},
            ],
            "temperature": 0.0,
            "max_tokens": max_tokens,
            "keep_session": False,
        }
    ).encode("utf-8")
    req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"}, method="POST")
    try:
        with _LOOPBACK_OPENER.open(req, timeout=180.0) as resp:
            payload = json.loads(resp.read().decode("utf-8"))
            content = payload["choices"][0]["message"]["content"]
            return str(content)
    except Exception:
        return None


def extract_fenced_block(raw_text: str) -> str:
    if "```" not in raw_text:
        return raw_text.strip()
    parts = raw_text.split("```")
    blocks: List[str] = []
    # Collect odd-indexed segments (inside ``` ... ```), including a trailing unclosed fence if truncated
    for idx in range(1, len(parts), 2):
        blk = parts[idx]
        first_nl = blk.find("\n")
        if first_nl != -1 and blk[:first_nl].strip().replace("-", "").isalnum():
            blk = blk[first_nl + 1 :]
        blk = blk.strip()
        if blk:
            blocks.append(blk)
    if not blocks:
        return raw_text.strip()
    for b in blocks:
        if "def " in b or "theorem " in b:
            return b
    return blocks[0]


def run_sibling_invariant_smoke_suites(portfolio_root: Path, timeout_sec: float = 45.0) -> Dict[str, Any]:
    """Run fast deterministic invariant checks across key sibling repos with `-B` (zero `.pyc`)."""
    targets = [
        ("das-autoevolve-agi", ["tests/test_autoevolve_invariants.py"]),
        (
            "das-unified-ql-agi",
            [
                "-m",
                "unittest",
                "tests.test_das_unified_ql_agi.TestTCOPQuantumCore.test_01_cech_obstruction_and_exact_descent",
                "tests.test_das_unified_ql_agi.TestVerifiersAndAutonomousRuntime.test_10_slow_promotion_gate_rejects_nll_only_zero_accuracy_gain",
            ],
        ),
        (
            "finite-simple-group-obstruction-forcing",
            [
                "-m",
                "unittest",
                "tests.test_cotg_all.TestCOTGArtifacts.test_errata_regression_guards",
                "tests.test_cotg_all.TestCOTGArtifacts.test_lean4_161_literal_zero_axiom_declarations_and_receipt",
            ],
        ),
    ]
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    results: Dict[str, Any] = {}
    all_ok = True
    for repo_name, args in targets:
        repo_dir = portfolio_root / repo_name
        if not repo_dir.is_dir():
            results[repo_name] = {"skipped": True, "reason": "repo_not_present"}
            continue
        t0 = time.perf_counter()
        proc = subprocess.run(
            [sys.executable, "-B", *args],
            cwd=str(repo_dir),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
        ok = proc.returncode == 0
        all_ok = all_ok and ok
        results[repo_name] = {
            "passed": ok,
            "exit_code": proc.returncode,
            "duration_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        }
    return {"all_passed": all_ok, "suites": results}


def run_six_hour_cycle(
    orchestrator_root: Optional[Path] = None,
    portfolio_root: Optional[Path] = None,
    max_tasks_per_cycle: int = 4,
    max_teacher_quota: int = DEFAULT_MAX_TEACHER_QUOTA_PER_CYCLE,
    use_reference_local_solver_when_offline: bool = True,
    enable_inprocess_gpu_llm: bool = False,
) -> Dict[str, Any]:
    orch_root = (orchestrator_root or Path(__file__).resolve().parents[1]).resolve()
    port_root = resolve_portfolio_root(portfolio_root)
    ledger_dir = orch_root / "ledger"
    ledger_dir.mkdir(parents=True, exist_ok=True)

    started_at = time.time()
    cycle_id = datetime.now(timezone.utc).strftime("CYCLE-%Y%m%dT%H%M%SZ")

    gov = HardwareLeaseGovernor(ledger_dir / "orchestrator_state.sqlite3")
    ledger = EvolutionLedger(
        ledger_dir / "orchestrator_state.sqlite3",
        portfolio_root=port_root,
        max_teacher_quota_per_cycle=max_teacher_quota,
    )

    # Sub-Phase 1: Portfolio, Hygiene & Hardware Circuit-Breaker Preflight
    cb_ok, cb_reason, tel = gov.check_circuit_breakers()
    portfolio = scan_portfolio_health(port_root)
    orch_hygiene = scan_repo_hygiene(orch_root)
    seeded = ledger.seed_frontier_backlog(max_mathpy_challenges=25)
    loopback_llms = probe_loopback_llm_endpoints()

    if not cb_ok:
        finished_at = time.time()
        receipt = ledger.record_cycle_receipt(
            cycle_id=cycle_id,
            started_at=started_at,
            finished_at=finished_at,
            teacher_used=0,
            local_solved=0,
            teacher_solved=0,
            summary_dict={"aborted_by_circuit_breaker": cb_reason, "hygiene": orch_hygiene},
        )
        return receipt

    # Sub-Phase 2: Sibling Fast Regression Sweep (hard gate before frontier mutations!)
    smoke = run_sibling_invariant_smoke_suites(port_root)
    if not smoke["all_passed"]:
        finished_at = time.time()
        return ledger.record_cycle_receipt(
            cycle_id=cycle_id,
            started_at=started_at,
            finished_at=finished_at,
            teacher_used=0,
            local_solved=0,
            teacher_solved=0,
            summary_dict={"aborted_by_failed_sibling_smoke": smoke, "hygiene": orch_hygiene},
        )

    # Sub-Phase 3: Local-First Frontier Execution (`READY_LOCAL` tasks)
    has_loopback_35b = bool(loopback_llms.get("qwen4_hyperstream_35b_8789"))
    tier1_engine: Any = None
    tier0_probe_ok: Optional[bool] = None

    if has_loopback_35b:
        lease_tier = "tier2_qwen4_35b_hyperstream"
    elif enable_inprocess_gpu_llm:
        lease_tier = "tier1_qwen7b_nf4"
    else:
        lease_tier = "idle_cpu_audit"

    lease_ok, lease_msg = gov.acquire_lease(cycle_id, lease_tier, ttl_seconds=1800.0, telemetry=tel)
    local_solved = 0
    attempt_logs: List[Dict[str, Any]] = []

    try:
        if lease_ok:
            if enable_inprocess_gpu_llm and not has_loopback_35b:
                try:
                    from orchestrator.local_llm_engine import Tier0QuatSO4AgentBackend, Tier1Qwen7BNF4Backend

                    t0_eng = Tier0QuatSO4AgentBackend(
                        governor=None,
                        portfolio_root=port_root,
                        auto_load_promoted_adapter=True,
                        orchestrator_root=orch_root,
                    )
                    t0_res = t0_eng.query_tool_agent(
                        "Create a two-qubit Bell pair and check its entanglement entropy and measurement probabilities."
                    )
                    tier0_probe_ok = bool(t0_res.get("verified"))
                    t0_eng.unload()

                    tier1_engine = Tier1Qwen7BNF4Backend(
                        governor=None,
                        auto_load_promoted_adapter=True,
                        orchestrator_root=orch_root,
                    )
                except Exception:
                    tier1_engine = None

            with ledger._connect() as conn:
                ready_rows = conn.execute(
                    """
                    SELECT task_id, domain, prompt, spec_json
                    FROM frontier_tasks
                    WHERE status = 'READY_LOCAL'
                    ORDER BY consecutive_local_stalls ASC, task_id ASC
                    LIMIT ?
                    """,
                    (max_tasks_per_cycle,),
                ).fetchall()

            for tid, domain, prompt, spec_raw in ready_rows:
                spec = json.loads(spec_raw)
                cand_src: Optional[str] = None
                origin = "local_reference_verifier_probe"

                if has_loopback_35b:
                    sys_p = (
                        "Return ONLY valid Python code (no imports of os/sys/subprocess, no type/dunder)."
                        if domain == "code_maintenance"
                        else "Return ONLY valid zero-import Lean 4.36.0 code without sorry, omega, simp, or native_decide."
                    )
                    raw_ans = query_loopback_openai_chat(8789, sys_p, prompt)
                    if raw_ans:
                        cand_src = extract_fenced_block(raw_ans)
                        origin = "local_35b"
                elif tier1_engine is not None:
                    sys_p = (
                        "Return ONLY concise valid Python 3 code inside ```python ... ``` (no os/sys/subprocess, no type(...), no __dunder__)."
                        if domain == "code_maintenance"
                        else "Return ONLY valid zero-import Lean 4.36.0 code inside ```lean ... ``` at literal zero axioms [] (no sorry, omega, simp, decide, or native_decide)."
                    )
                    gen_r = tier1_engine.generate(sys_p, prompt, max_new_tokens=640, temperature=0.0, seed=42)
                    cand_src = extract_fenced_block(gen_r.text)
                    origin = "local_7b_hlora" if tier1_engine.adapter_loaded else "local_7b"

                if cand_src is None and use_reference_local_solver_when_offline:
                    cand_src = spec.get("reference_baseline_patch") or spec.get("verified_zero_axiom_proof")
                    origin = "local_reference_verifier_probe"

                if cand_src is not None:
                    out = ledger.submit_candidate_and_verify(
                        cycle_id=cycle_id,
                        task_id=tid,
                        origin=origin,
                        candidate_artifact=cand_src,
                        teacher_used_this_cycle=0,
                    )
                    if out["accepted"] and origin != "local_reference_verifier_probe":
                        local_solved += 1
                    attempt_logs.append({"task_id": tid, "domain": domain, "origin": origin, **out})
    finally:
        if tier1_engine is not None:
            tier1_engine.unload()
        gov.release_lease(cycle_id)

    # Sub-Phase 4: Snapshot, Receipt & Human-Readable Cycle Briefing
    snap = ledger.ledger_snapshot()
    finished_at = time.time()
    summary = {
        "hardware_lease": lease_msg,
        "gpu_name": tel.gpu_name,
        "free_ram_gib": tel.free_ram_gib,
        "gpu_used_vram_mib": tel.gpu_used_vram_mib,
        "gpu_temp_c": tel.gpu_temp_c,
        "portfolio_present_repos": portfolio["present_repos"],
        "portfolio_total_repos": portfolio["total_registered_repos"],
        "orchestrator_hygiene_clean": orch_hygiene["clean"],
        "sibling_smoke_all_passed": smoke["all_passed"],
        "loopback_llm_servers": loopback_llms,
        "inprocess_gpu_llm_enabled": enable_inprocess_gpu_llm,
        "tier0_quatso4_tool_probe_verified": tier0_probe_ok,
        "backlog_seeded": seeded,
        "attempts": attempt_logs,
        "ledger_snapshot": snap,
    }
    receipt = ledger.record_cycle_receipt(
        cycle_id=cycle_id,
        started_at=started_at,
        finished_at=finished_at,
        teacher_used=0,
        local_solved=local_solved,
        teacher_solved=0,
        summary_dict=summary,
    )

    (ledger_dir / "latest_cycle_receipt.json").write_text(
        json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    briefing_md = _format_cycle_briefing_markdown(receipt)
    (ledger_dir / "LATEST_CYCLE_BRIEFING.md").write_text(briefing_md, encoding="utf-8")
    return receipt


def _format_cycle_briefing_markdown(receipt: Dict[str, Any]) -> str:
    s = receipt["summary"]
    snap = s["ledger_snapshot"]
    lines = [
        f"# DAS Self-Evolving Orchestrator — 6-Hour Cycle Receipt `{receipt['cycle_id']}`",
        "",
        f"- **Receipt SHA-256:** `{receipt['receipt_sha256']}`",
        f"- **Previous Cycle SHA-256:** `{receipt['prev_cycle_sha256']}`",
        f"- **Portfolio Coverage:** `{s['portfolio_present_repos']} / {s['portfolio_total_repos']}` sibling repositories verified",
        f"- **Hardware Envelope:** `{s['gpu_name']}` | VRAM used `{s['gpu_used_vram_mib']} MiB` | Temp `{s['gpu_temp_c']} C` | Free RAM `{s['free_ram_gib']} GiB`",
        f"- **Sibling Invariant Smoke Suites:** `{'PASS' if s['sibling_smoke_all_passed'] else 'FAIL'}` | **Hygiene Clean:** `{s['orchestrator_hygiene_clean']}`",
        f"- **Solved This Cycle:** Local `{receipt['local_solved']}` | Teacher `{receipt['teacher_solved']}` (Teacher Quota Used: `{receipt['teacher_used']} / {receipt['teacher_quota']}`)",
        f"- **Cumulative Verified Trajectories:** `{snap['verified_trajectories_count']}` (Sleep Consolidation Eligible `>= 200`: `{snap['sleep_consolidation_eligible']}`)",
        f"- **Frontier Tasks by Status:** `{json.dumps(snap['tasks_by_status'], sort_keys=True)}`",
        "",
        "## Pending 3-Stall Budgeted Cloud Teacher Escalation Queue",
    ]
    pending = snap["pending_teacher_escalation_tasks"]
    if not pending:
        lines.append("- None (`0` tasks have hit 3 consecutive local stalls).")
    else:
        for p in pending:
            lines.append(
                f"- `{p['task_id']}` ({p['domain']}, stalls=`{p['stalls']}`, last=`{p['last_verdict']}`): {p['title']}"
            )
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="DAS 18-Repository Self-Evolving AGI Orchestrator")
    parser.add_argument(
        "--mode",
        choices=("six-hour-cycle", "status", "portfolio-audit", "goldbach-frontier-sprint"),
        default="six-hour-cycle",
    )
    parser.add_argument("--max-tasks", type=int, default=4)
    parser.add_argument("--teacher-quota", type=int, default=DEFAULT_MAX_TEACHER_QUOTA_PER_CYCLE)
    parser.add_argument("--strict-live-llm-only", action="store_true")
    parser.add_argument("--disable-inprocess-gpu-llm", action="store_true")
    parser.add_argument("--adapter-mode", type=str, default="promoted_v2")
    args = parser.parse_args()

    orch_root = Path(__file__).resolve().parents[1]
    port_root = resolve_portfolio_root()

    if args.mode == "goldbach-frontier-sprint":
        from orchestrator.local_hierarchical_formalizer import evaluate_local_hierarchical_formalizer

        out_path = orch_root / "results" / "latest_goldbach_frontier_sprint.json"
        rep = evaluate_local_hierarchical_formalizer(
            orchestrator_root=orch_root,
            adapter_mode=args.adapter_mode,
            tier1_repair_rounds=2,
            enable_tier2_escalation=not args.disable_inprocess_gpu_llm,
            output_json=out_path,
        )
        print(json.dumps(rep["summary"], indent=2, ensure_ascii=False))
        return

    if args.mode == "portfolio-audit":
        rep = scan_portfolio_health(port_root)
        print(json.dumps(rep, indent=2, ensure_ascii=False))
        return

    if args.mode == "status":
        ledger = EvolutionLedger(orch_root / "ledger" / "orchestrator_state.sqlite3", portfolio_root=port_root)
        gov = HardwareLeaseGovernor(orch_root / "ledger" / "orchestrator_state.sqlite3")
        print(
            json.dumps(
                {"hardware": gov.current_status(), "ledger": ledger.ledger_snapshot()},
                indent=2,
                ensure_ascii=False,
            )
        )
        return

    receipt = run_six_hour_cycle(
        orchestrator_root=orch_root,
        portfolio_root=port_root,
        max_tasks_per_cycle=args.max_tasks,
        max_teacher_quota=args.teacher_quota,
        use_reference_local_solver_when_offline=not args.strict_live_llm_only,
        enable_inprocess_gpu_llm=not args.disable_inprocess_gpu_llm,
    )
    print(
        json.dumps(
            {
                "cycle_id": receipt["cycle_id"],
                "receipt_sha256": receipt["receipt_sha256"],
                "local_solved": receipt["local_solved"],
                "pending_teacher_queue": receipt["pending_teacher_queue"],
                "total_verified_trajectories": receipt["total_verified_trajectories"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
