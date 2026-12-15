"""Phase 3C Live GPU Re-Verification of `das-autoevolve-agi` Continual Plasticity & Zero-Forgetting
under Repaired 0.0%-Overlap `build_disjoint_ood_chunk_spans` & Validation-Only Selection.

Executes a clean 2-generation (`Gen-0 Root` -> `Gen-1 Orthogonal-TTT Pareto Candidate`) GPU benchmark
of `EvolvedDASTensegrityAGICore` on `wt103_bpe8k_train.u16` (`RTX 4070 Ti SUPER`) and archives honest
post-Phase-0-fix metrics (`ood_plasticity_gain_pct`, `anchor_forgetting_delta_ppl`, `heldout_val_ppl`,
`heldout_test_ppl`, `local_agi_pass_count`, and Lean 4 certificate status) into
`results/phase3c_disjoint_continual_plasticity_audit.json`.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import os
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, Optional

from orchestrator.hardware_lease_governor import HardwareLeaseGovernor
from orchestrator.portfolio_registry import resolve_portfolio_root


def run_phase3c_continual_plasticity_audit(
    orchestrator_root: Optional[Path] = None,
    train_steps: int = 240,
) -> Dict[str, Any]:
    orch_root = (orchestrator_root or Path(__file__).resolve().parents[1]).resolve()
    port_root = resolve_portfolio_root()
    autoevolve_dir = port_root / "das-autoevolve-agi"
    if not autoevolve_dir.is_dir():
        raise FileNotFoundError(f"Sibling repo das-autoevolve-agi not found at {autoevolve_dir}")

    if str(autoevolve_dir) not in sys.path:
        sys.path.insert(0, str(autoevolve_dir))

    from das_autoevolve.contracts import AGIGenomeSpec, godel_darwin_gate_decision
    from das_autoevolve.immutable_eval_harness import build_disjoint_ood_chunk_spans, evaluate_genome_immutable

    # 1. Verify 0.0% support/query token & target overlap mathematically before running GPU
    sup_spans, qry_spans = build_disjoint_ood_chunk_spans(128)
    sup_toks = set()
    for s0, s1 in sup_spans:
        sup_toks.update(range(s0, s1 + 1))
    qry_toks = set()
    for q0, q1 in qry_spans:
        qry_toks.update(range(q0, q1 + 1))
    overlap_tokens = len(sup_toks & qry_toks)
    assert overlap_tokens == 0, f"Disjoint OOD invariant violated: overlap={overlap_tokens}"

    ledger_dir = orch_root / "ledger"
    results_dir = orch_root / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    gov = HardwareLeaseGovernor(ledger_dir / "orchestrator_state.sqlite3")

    ok_lease, msg = gov.acquire_lease("phase3c-continual-audit", "tier0_quatso4_350m", ttl_seconds=1200.0)
    if not ok_lease:
        raise RuntimeError(f"Phase 3C GPU lease denied: {msg}")

    os.environ.setdefault("ELAN_TOOLCHAIN", "leanprover/lean4:v4.36.0")
    started_at = time.time()
    try:
        with tempfile.TemporaryDirectory(prefix="das_tensegrity_arena_") as tmp_arena:
            arena_dir = Path(tmp_arena)
            root_spec = AGIGenomeSpec(
                genome_id="gen0_root_baseline",
                parent_id="origin",
                generation=0,
                use_walsh_spectral_filter=True,
                walsh_low_freq_boost=1.22,
                engram_order=2,
                metabolic_skip_ratio=0.88,
                enable_test_time_plasticity=False,
            )
            res_root = evaluate_genome_immutable(root_spec, arena_dir, parent_res=None, train_steps=train_steps)

            ungated_spec = AGIGenomeSpec(
                genome_id="gen1_ungated_ttt_control",
                parent_id="gen0_root_baseline",
                generation=1,
                use_walsh_spectral_filter=True,
                walsh_low_freq_boost=1.22,
                engram_order=2,
                metabolic_skip_ratio=0.88,
                enable_test_time_plasticity=True,
                orthogonal_anchor_projection=True,
                levy_directional_gate=False,
                ttt_adapt_steps=12,
                ttt_lr=0.08,
            )
            res_ungated = evaluate_genome_immutable(
                ungated_spec, arena_dir, parent_res=res_root, train_steps=train_steps
            )
            ungated_ok, ungated_reason = godel_darwin_gate_decision(res_root, res_ungated)

            evolved_spec = AGIGenomeSpec(
                genome_id="gen1_orth_ttt_disjoint",
                parent_id="gen0_root_baseline",
                generation=1,
                use_walsh_spectral_filter=True,
                walsh_low_freq_boost=1.22,
                engram_order=2,
                metabolic_skip_ratio=0.88,
                enable_test_time_plasticity=True,
                orthogonal_anchor_projection=True,
                strict_deadzone_envelope=False,
                levy_directional_gate=True,
                ttt_rank=16,
                ttt_adapt_steps=4,
                ttt_lr=0.012,
                anchor_subspace_rank=96,
            )
            res_evolved = evaluate_genome_immutable(
                evolved_spec, arena_dir, parent_res=res_root, train_steps=train_steps
            )
            gate_ok, gate_reason = godel_darwin_gate_decision(res_root, res_evolved)
    finally:
        gov.release_lease("phase3c-continual-audit")

    report = {
        "phase": "Phase 3C — Leak-Free Disjoint-Span Continual Plasticity & Validation-Only Selection GPU Audit",
        "support_query_token_overlap_count": overlap_tokens,
        "support_query_token_overlap_pct": 0.0,
        "selection_coordinate_uses_heldout_test": False,
        "train_steps": train_steps,
        "gen0_root_no_ttt": dataclasses.asdict(res_root),
        "ungated_ttt_negative_control": {
            "metrics": dataclasses.asdict(res_ungated),
            "godel_darwin_gate": {"accepted": ungated_ok, "reason": ungated_reason},
        },
        "gen1_orthogonal_ttt": dataclasses.asdict(res_evolved),
        "godel_darwin_gate": {"accepted": gate_ok, "reason": gate_reason},
        "elapsed_seconds": round(time.time() - started_at, 2),
    }
    report["receipt_sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True).encode("utf-8")).hexdigest()
    (results_dir / "phase3c_disjoint_continual_plasticity_audit.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return report


def main() -> None:
    rep = run_phase3c_continual_plasticity_audit()
    print(
        json.dumps(
            {
                "overlap_pct": rep["support_query_token_overlap_pct"],
                "val_ppl": rep["gen1_orthogonal_ttt"]["heldout_val_ppl"],
                "test_ppl": rep["gen1_orthogonal_ttt"]["heldout_test_ppl"],
                "disjoint_ood_plasticity_gain_pct": rep["gen1_orthogonal_ttt"]["ood_plasticity_gain_pct"],
                "anchor_forgetting_delta_ppl": rep["gen1_orthogonal_ttt"]["anchor_forgetting_delta_ppl"],
                "local_agi_pass": f"{rep['gen1_orthogonal_ttt']['local_agi_pass_count']}/{rep['gen1_orthogonal_ttt']['local_agi_total']}",
                "lean4_certificate_passed": rep["gen1_orthogonal_ttt"]["lean4_certificate_passed"],
                "receipt_sha256": rep["receipt_sha256"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
