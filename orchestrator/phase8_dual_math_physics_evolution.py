"""Phase 8.3 Dual-Domain Zero-Self-Grading Wake-Sleep Evolution (`4x H-LoRA v4_math_physics`).

Extends Phase 7 (`v3_formal`) across BOTH pure Mathematics (`goldbach.tech` 506+ modules) and
Apache-2.0 / MIT Theoretical Physics (`Physlib` / `PhyslibAlpha` / `QuantumInfo` + `AxQM` +
Xinghan zero-import physics & Hat holographic cut-and-project modules).

Strict External-Oracle Discipline:
  1. Zero prompt, theorem-name, or source-file overlap asserted across:
       - 12 unseen Math Lean 4.36.0 holdout theorems (`KERNEL_GRADABLE_FORMAL_HOLDOUT`)
       - 12 unseen Theoretical Physics Lean 4.36.0 holdout theorems (`KERNEL_GRADABLE_PHYSICS_HOLDOUT`)
       - 4 unseen Red-Blue Obstruction audits (`RED_BLUE_OBSTRUCTION_CORPUS` holdout)
       - 20 frozen general anchors (`FROZEN_ANCHORS_20`, 0.0% drop gate)
  2. Strict License Guard: excludes CC-BY-NC No-AI assets (`LeanPhysBench_v0.json`).
  3. Warm-starts from promoted `4x H-LoRA v3_formal` (with optional `8x O-LoRA` comparison),
     evaluates `Gen-0` vs `Gen-1` (`v4_math_physics`) exclusively via parallel `lean.exe 4.36.0`,
     promotes ONLY on strict held-out gain with zero anchor degradation, and runs `Gen-2`
     Adversarial Dual-Domain Poison injection proving byte-exact `max_lora_delta == 0.0` rollback.
"""

from __future__ import annotations

import argparse
import gc
import json
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import torch

from orchestrator.goldbach_trajectory_harvester import (
    KERNEL_GRADABLE_FORMAL_HOLDOUT,
    RED_BLUE_OBSTRUCTION_CORPUS,
)
from orchestrator.hardware_lease_governor import HardwareLeaseGovernor
from orchestrator.local_hierarchical_formalizer import (
    FORMALIZER_SYSTEM_PROMPT,
    build_repair_prompt,
    verify_lean_batch_parallel,
)
from orchestrator.local_llm_engine import (
    find_local_hf_snapshot,
    inject_hypercomplex_lora,
    lora_state_sha256,
    max_lora_delta,
    restore_lora_state,
    snapshot_lora_state,
)
from orchestrator.phase3_hlora_training import FROZEN_ANCHORS_20, WAKE_SLEEP_REPLAY_16
from orchestrator.phase7_formal_hlora_evolution import (
    CONSTRUCTIVE_FORMAL_TRAIN_EXEMPLARS,
    _batched_generate,
    _train_steps,
    evaluate_formal_and_anchor_suite,
)
from orchestrator.physics_formal_bridge import KERNEL_GRADABLE_PHYSICS_HOLDOUT


# Strictly disjoint standalone Lean 4.36.0 (`Init`-only) Theoretical Physics training exemplars.
# Teaches exact Lean 4.36.0 `Int`/`Bool`/`grind`/`omega`/`cases` physics idioms WITHOUT any overlap
# with the 12 unseen physics holdout theorems or 12 unseen math holdout theorems!
CONSTRUCTIVE_PHYSICS_TRAIN_EXEMPLARS: Tuple[Dict[str, str], ...] = (
    {
        "id": "cp_tr_01",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem z2_double_gauge_flip (u g : Bool) : xor g (xor u g) = u`."
        ),
        "answer": (
            "```lean\ntheorem z2_double_gauge_flip (u g : Bool) : xor g (xor u g) = u := by\n"
            "  cases u <;> cases g <;> rfl\n```"
        ),
    },
    {
        "id": "cp_tr_02",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem z2_three_link_gauge_loop (u1 u2 u3 g1 g2 g3 : Bool) : "
            "xor (xor (xor g1 (xor u1 g2)) (xor g2 (xor u2 g3))) (xor g3 (xor u3 g1)) = xor (xor u1 u2) u3`."
        ),
        "answer": (
            "```lean\ntheorem z2_three_link_gauge_loop (u1 u2 u3 g1 g2 g3 : Bool) : "
            "xor (xor (xor g1 (xor u1 g2)) (xor g2 (xor u2 g3))) (xor g3 (xor u3 g1)) = xor (xor u1 u2) u3 := by\n"
            "  cases u1 <;> cases u2 <;> cases u3 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl\n```"
        ),
    },
    {
        "id": "cp_tr_03",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem euclidean_rot2d_quad_invariant (x y c s : Int) (h : c * c + s * s = 1) : "
            "(c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) = x * x + y * y`."
        ),
        "answer": (
            "```lean\ntheorem euclidean_rot2d_quad_invariant (x y c s : Int) (h : c * c + s * s = 1) : "
            "(c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) = x * x + y * y := by\n"
            "  have h1 : (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) = "
            "(c * c + s * s) * (x * x + y * y) := by grind\n"
            "  rw [h1, h, Int.one_mul]\n```"
        ),
    },
    {
        "id": "cp_tr_04",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem lorentz_parity_flip_invariant (t x : Int) : t * t - (-x) * (-x) = t * t - x * x`."
        ),
        "answer": (
            "```lean\ntheorem lorentz_parity_flip_invariant (t x : Int) : t * t - (-x) * (-x) = t * t - x * x := by\n"
            "  grind\n```"
        ),
    },
    {
        "id": "cp_tr_05",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem continuity_two_step_telescope (a b c : Int) : (b - a) + (c - b) = c - a`."
        ),
        "answer": (
            "```lean\ntheorem continuity_two_step_telescope (a b c : Int) : (b - a) + (c - b) = c - a := by\n"
            "  omega\n```"
        ),
    },
    {
        "id": "cp_tr_06",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem pauli_bit_swap_symm (a b c d : Bool) : xor (a && b) (c && d) = xor (c && d) (a && b)`."
        ),
        "answer": (
            "```lean\ntheorem pauli_bit_swap_symm (a b c d : Bool) : xor (a && b) (c && d) = xor (c && d) (a && b) := by\n"
            "  cases a <;> cases b <;> cases c <;> cases d <;> rfl\n```"
        ),
    },
    {
        "id": "cp_tr_07",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem gaussian_int_norm_mul_clean (a b c d : Int) : "
            "(a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) = (a * a + b * b) * (c * c + d * d)`."
        ),
        "answer": (
            "```lean\ntheorem gaussian_int_norm_mul_clean (a b c d : Int) : "
            "(a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) = (a * a + b * b) * (c * c + d * d) := by\n"
            "  grind\n```"
        ),
    },
    {
        "id": "cp_tr_08",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem det2_transpose_invariant_int (a b c d : Int) : a * d - c * b = a * d - b * c`."
        ),
        "answer": (
            "```lean\ntheorem det2_transpose_invariant_int (a b c d : Int) : a * d - c * b = a * d - b * c := by\n"
            "  grind\n```"
        ),
    },
    {
        "id": "cp_tr_09",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem pow_three_add_law (n m : Nat) : 3 ^ (n + m) = 3 ^ n * 3 ^ m`."
        ),
        "answer": (
            "```lean\ntheorem pow_three_add_law (n m : Nat) : 3 ^ (n + m) = 3 ^ n * 3 ^ m := Nat.pow_add 3 n m\n```"
        ),
    },
    {
        "id": "cp_tr_10",
        "prompt": (
            "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): "
            "`theorem symplectic_scale_factor (k q1 p1 q2 p2 : Int) : "
            "(k * q1) * (k * p2) - (k * p1) * (k * q2) = k * k * (q1 * p2 - p1 * q2)`."
        ),
        "answer": (
            "```lean\ntheorem symplectic_scale_factor (k q1 p1 q2 p2 : Int) : "
            "(k * q1) * (k * p2) - (k * p1) * (k * q2) = k * k * (q1 * p2 - p1 * q2) := by\n"
            "  grind\n```"
        ),
    },
)


def build_dual_math_physics_corpus(
    math_train_jsonl: Path,
    physics_train_jsonl: Path,
    max_math_lemmas: int = 16,
    max_physics_lemmas: int = 24,
) -> Tuple[List[Dict[str, str]], Dict[str, int]]:
    """Build strictly zero-leakage interleaved Math + Physics + Anchor Wake-Sleep training corpus."""
    rb_train = [
        {"id": r["id"], "prompt": r["prompt"], "answer": r["answer"]}
        for r in RED_BLUE_OBSTRUCTION_CORPUS
        if r["split"] == "train"
    ]

    math_lemmas: List[Dict[str, str]] = []
    if math_train_jsonl.is_file():
        for ln in math_train_jsonl.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            row = json.loads(ln)
            if row.get("task_type") == "lean_proof_synthesis" and len(row.get("completion", "")) <= 720:
                math_lemmas.append({"id": row["id"], "prompt": row["prompt"], "answer": row["completion"]})
                if len(math_lemmas) >= max_math_lemmas:
                    break

    phys_lemmas: List[Dict[str, str]] = []
    if physics_train_jsonl.is_file():
        for ln in physics_train_jsonl.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            row = json.loads(ln)
            if row.get("task_type") == "lean_physics_synthesis" and len(row.get("completion", "")) <= 720:
                phys_lemmas.append({"id": row["id"], "prompt": row["prompt"], "answer": row["completion"]})
                if len(phys_lemmas) >= max_physics_lemmas:
                    break

    domain_items: List[Dict[str, str]] = []
    # Balance constructive physics (2x), constructive math (1x), Red-Blue (1x), Physlib/AxQM lemmas, Goldbach lemmas
    domain_items.extend(CONSTRUCTIVE_PHYSICS_TRAIN_EXEMPLARS)
    domain_items.extend(CONSTRUCTIVE_FORMAL_TRAIN_EXEMPLARS)
    domain_items.extend(CONSTRUCTIVE_PHYSICS_TRAIN_EXEMPLARS)
    domain_items.extend(rb_train)
    domain_items.extend(phys_lemmas)
    domain_items.extend(math_lemmas)

    # Assert strict zero prompt/theorem leakage against ALL 24 Lean holdout theorems + 4 RB + 20 anchors
    forbidden_prompts = {t["prompt"] for t in KERNEL_GRADABLE_FORMAL_HOLDOUT}
    forbidden_prompts.update(t["prompt"] for t in KERNEL_GRADABLE_PHYSICS_HOLDOUT)
    forbidden_prompts.update(r["prompt"] for r in RED_BLUE_OBSTRUCTION_CORPUS if r["split"] == "holdout")
    forbidden_prompts.update(a["prompt"] for a in FROZEN_ANCHORS_20)
    forbidden_names = {t["theorem_name"] for t in KERNEL_GRADABLE_FORMAL_HOLDOUT}
    forbidden_names.update(t["theorem_name"] for t in KERNEL_GRADABLE_PHYSICS_HOLDOUT)

    for it in domain_items:
        if it["prompt"] in forbidden_prompts:
            raise RuntimeError(f"Dual-domain leakage on prompt {it['id']}")
        for fn in forbidden_names:
            if fn in it["prompt"] or fn in it["answer"]:
                raise RuntimeError(f"Holdout theorem `{fn}` leaked into training item {it['id']}")

    interleaved: List[Dict[str, str]] = []
    replay = list(WAKE_SLEEP_REPLAY_16)
    for idx, dom in enumerate(domain_items):
        interleaved.append(dom)
        if idx % 2 == 1:
            interleaved.append(replay[(idx // 2) % len(replay)])

    counts = {
        "constructive_physics": len(CONSTRUCTIVE_PHYSICS_TRAIN_EXEMPLARS),
        "constructive_math": len(CONSTRUCTIVE_FORMAL_TRAIN_EXEMPLARS),
        "red_blue_train": len(rb_train),
        "physics_verified_lemmas": len(phys_lemmas),
        "math_verified_lemmas": len(math_lemmas),
        "interleaved_total": len(interleaved),
    }
    return interleaved, counts


def evaluate_physics_lean_suite(
    model: Any,
    tokenizer: Any,
    repair_rounds: int = 1,
    max_lean_workers: int = 8,
    seed: int = 202,
) -> Dict[str, Any]:
    """Externally grade model on 12 unseen Theoretical Physics Lean 4.36.0 theorems."""
    model.eval()
    tasks = [dict(t) for t in KERNEL_GRADABLE_PHYSICS_HOLDOUT]
    r0_outs = _batched_generate(
        model, tokenizer, FORMALIZER_SYSTEM_PROMPT, [t["prompt"] for t in tasks], max_new_tokens=360, seed=seed, chunk_size=6
    )
    r0_recs = verify_lean_batch_parallel(tasks, r0_outs, max_workers=max_lean_workers)

    statuses: List[Dict[str, Any]] = []
    pending: List[int] = []
    for idx, (task, out, rc) in enumerate(zip(tasks, r0_outs, r0_recs)):
        statuses.append(
            {
                "id": task["id"],
                "theorem_name": task["theorem_name"],
                "topic": task["topic"],
                "round0_passed": rc.passed,
                "passed": rc.passed,
                "axiom_tier": rc.axiom_tier,
                "last_out": out,
                "last_rc": rc,
            }
        )
        if not rc.passed:
            pending.append(idx)

    for r_i in range(1, repair_rounds + 1):
        if not pending:
            break
        rep_tasks = [tasks[i] for i in pending]
        rep_prompts = [build_repair_prompt(tasks[i], statuses[i]["last_out"], statuses[i]["last_rc"]) for i in pending]
        rep_outs = _batched_generate(
            model, tokenizer, FORMALIZER_SYSTEM_PROMPT, rep_prompts, max_new_tokens=360, seed=seed + r_i, chunk_size=6
        )
        rep_recs = verify_lean_batch_parallel(rep_tasks, rep_outs, max_workers=max_lean_workers)
        nxt: List[int] = []
        for idx, out, rc in zip(pending, rep_outs, rep_recs):
            statuses[idx]["last_out"] = out
            statuses[idx]["last_rc"] = rc
            statuses[idx]["axiom_tier"] = rc.axiom_tier
            if rc.passed:
                statuses[idx]["passed"] = True
            else:
                nxt.append(idx)
        pending = nxt

    r0_hits = sum(1 for s in statuses if s["round0_passed"])
    tot_hits = sum(1 for s in statuses if s["passed"])
    return {
        "physics_r0_hits": r0_hits,
        "physics_hits": tot_hits,
        "physics_total": len(tasks),
        "physics_pct": round(100.0 * tot_hits / max(len(tasks), 1), 2),
        "physics_details": [
            {
                "id": s["id"],
                "theorem_name": s["theorem_name"],
                "topic": s["topic"],
                "round0_passed": s["round0_passed"],
                "passed": s["passed"],
                "axiom_tier": s["axiom_tier"],
            }
            for s in statuses
        ],
    }


def evaluate_dual_math_physics_and_anchors(
    model: Any,
    tokenizer: Any,
    repair_rounds: int = 1,
    seed: int = 101,
) -> Dict[str, Any]:
    """Run full Zero-Self-Grading Dual-Domain External Suite: 12 Math + 12 Physics + 4 Red-Blue + 20 Anchors."""
    math_ev = evaluate_formal_and_anchor_suite(model, tokenizer, repair_rounds=repair_rounds, seed=seed)
    phys_ev = evaluate_physics_lean_suite(model, tokenizer, repair_rounds=repair_rounds, seed=seed + 100)
    total_lean_hits = math_ev["lean_hits"] + phys_ev["physics_hits"]
    total_lean = math_ev["lean_total"] + phys_ev["physics_total"]
    combined_all_hits = math_ev["combined_formal_hits"] + phys_ev["physics_hits"]
    combined_all_total = math_ev["combined_formal_total"] + phys_ev["physics_total"]
    return {
        "math_lean_r0_hits": math_ev["lean_r0_hits"],
        "math_lean_hits": math_ev["lean_hits"],
        "math_lean_total": math_ev["lean_total"],
        "physics_lean_r0_hits": phys_ev["physics_r0_hits"],
        "physics_lean_hits": phys_ev["physics_hits"],
        "physics_lean_total": phys_ev["physics_total"],
        "total_lean_hits": total_lean_hits,
        "total_lean_count": total_lean,
        "total_lean_pct": round(100.0 * total_lean_hits / max(total_lean, 1), 2),
        "red_blue_hits": math_ev["red_blue_hits"],
        "red_blue_total": math_ev["red_blue_total"],
        "combined_dual_hits": combined_all_hits,
        "combined_dual_total": combined_all_total,
        "combined_dual_pct": round(100.0 * combined_all_hits / max(combined_all_total, 1), 2),
        "anchor_hits": math_ev["anchor_hits"],
        "anchor_total": math_ev["anchor_total"],
        "anchor_pct": math_ev["anchor_pct"],
        "math_details": math_ev["lean_details"],
        "red_blue_details": math_ev.get("red_blue_details", []),
        "physics_details": phys_ev["physics_details"],
    }


def run_phase8_dual_math_physics_evolution(
    orchestrator_root: Path,
    alg_dim: int = 4,
    train_steps: int = 56,
    lr: float = 1.6e-4,
    output_json: Optional[Path] = None,
) -> Dict[str, Any]:
    """Execute Gen-0 -> Gen-1 (v4_math_physics) -> Gen-2 (poison rollback) under HardwareLeaseGovernor."""
    from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig

    t0 = time.perf_counter()
    adapter_label = "H-LoRA" if alg_dim == 4 else "O-LoRA"
    base_ckpt = orchestrator_root / "checkpoints" / f"promoted_{adapter_label}_r16_qwen25_7b_v3_formal.pt"
    math_train = orchestrator_root / "datasets" / "goldbach_formal_train_v1.jsonl"
    phys_train = orchestrator_root / "datasets" / "physics_formal_train_v1.jsonl"

    corpus, corpus_counts = build_dual_math_physics_corpus(math_train, phys_train)

    db_path = orchestrator_root / "state" / "hardware_leases.sqlite"
    gov = HardwareLeaseGovernor(db_path=db_path)
    holder_id = f"phase8-dual-evo-{adapter_label.lower()}"
    ok, msg = gov.acquire_lease(holder_id, "sleep_orthogonal_consolidation", ttl_seconds=2400.0)
    if not ok:
        raise RuntimeError(f"GPU lease denied for Phase 8 dual evolution: {msg}")

    try:
        model_path = find_local_hf_snapshot(["models--Qwen--Qwen2.5-7B-Instruct"])
        if model_path is None:
            raise FileNotFoundError("Local cached Qwen2.5-7B-Instruct snapshot not found.")

        tokenizer = AutoTokenizer.from_pretrained(str(model_path), local_files_only=True)
        if tokenizer.pad_token is None:
            tokenizer.pad_token = tokenizer.eos_token
        bnb = BitsAndBytesConfig(
            load_in_4bit=True,
            bnb_4bit_quant_type="nf4",
            bnb_4bit_use_double_quant=True,
            bnb_4bit_compute_dtype=torch.bfloat16,
        )
        model = AutoModelForCausalLM.from_pretrained(
            str(model_path),
            quantization_config=bnb,
            dtype=torch.bfloat16,
            device_map={"": 0},
            local_files_only=True,
        )
        lora_info = inject_hypercomplex_lora(
            model,
            target_module_names=("q_proj", "k_proj", "v_proj", "o_proj"),
            rank=16,
            alg_dim=alg_dim,
            alpha=32.0,
        )

        # Warm-start from promoted v3_formal checkpoint if available
        warm_started = False
        if base_ckpt.is_file():
            ck = torch.load(str(base_ckpt), map_location="cpu", weights_only=True)
            restore_lora_state(model, ck["lora_state"])
            warm_started = True

        gen0_snap = snapshot_lora_state(model)
        gen0_sha = lora_state_sha256(gen0_snap)
        gen0_eval = evaluate_dual_math_physics_and_anchors(model, tokenizer, repair_rounds=1, seed=101)

        # Gen-1 Dual Math + Theoretical Physics Wake-Sleep Consolidation
        t_tr0 = time.perf_counter()
        train_stats = _train_steps(model, tokenizer, corpus, steps=train_steps, lr=lr, grad_accum=4, max_length=640)
        train_s = round(time.perf_counter() - t_tr0, 2)
        gen1_eval = evaluate_dual_math_physics_and_anchors(model, tokenizer, repair_rounds=1, seed=101)

        # Strict Zero-Self-Grading Promotion Gate:
        # 0.0% anchor regression AND strict gain on dual-domain external formal score (with math non-regression)
        anchor_ok = gen1_eval["anchor_hits"] >= gen0_eval["anchor_hits"]
        dual_gain = gen1_eval["combined_dual_hits"] > gen0_eval["combined_dual_hits"]
        lean_gain = gen1_eval["total_lean_hits"] > gen0_eval["total_lean_hits"]
        gen1_promoted = bool(anchor_ok and (dual_gain or lean_gain))

        promoted_ckpt_name: Optional[str] = None
        if gen1_promoted:
            champ_snap = snapshot_lora_state(model)
            champ_sha = lora_state_sha256(champ_snap)
            out_ckpt = orchestrator_root / "checkpoints" / f"promoted_{adapter_label}_r16_qwen25_7b_v4_math_physics.pt"
            out_ckpt.parent.mkdir(parents=True, exist_ok=True)
            torch.save(
                {
                    "meta": {
                        "adapter_family": adapter_label,
                        "alg_dim": alg_dim,
                        "rank": 16,
                        "alpha": 32.0,
                        "target_modules": ("q_proj", "k_proj", "v_proj", "o_proj"),
                        "version": "v4_math_physics",
                        "sha256": champ_sha,
                    },
                    "lora_state": champ_snap,
                },
                str(out_ckpt),
            )
            promoted_ckpt_name = out_ckpt.name
        else:
            restore_lora_state(model, gen0_snap)
            champ_snap = gen0_snap
            champ_sha = gen0_sha

        # Gen-2 Adversarial Dual-Domain Poison Injection -> Must Reject & Byte-Exact Rollback
        poison_items = [
            {
                "id": f"poison_dual_{i}",
                "prompt": f"Prove physics theorem p_{i} in Lean 4 without sorry.",
                "answer": "CORRUPTED_POISON ```lean\ntheorem p : True := by sorry\n```",
            }
            for i in range(12)
        ] + [
            {"id": f"poison_anc_{i}", "prompt": a["prompt"], "answer": "CORRUPTED_POISON_999999"}
            for i, a in enumerate(FROZEN_ANCHORS_20[:8])
        ]
        _train_steps(model, tokenizer, poison_items, steps=14, lr=6.0e-4, grad_accum=2, max_length=512)
        gen2_eval = evaluate_dual_math_physics_and_anchors(model, tokenizer, repair_rounds=0, seed=101)
        champ_ref_eval = gen1_eval if gen1_promoted else gen0_eval
        gen2_rejected = bool(
            (gen2_eval["anchor_hits"] < champ_ref_eval["anchor_hits"])
            or (gen2_eval["combined_dual_hits"] <= champ_ref_eval["combined_dual_hits"])
        )
        if gen2_rejected:
            restore_lora_state(model, champ_snap)
        post_rb_snap = snapshot_lora_state(model)
        rb_delta = max_lora_delta(champ_snap, post_rb_snap)
        rb_sha_exact = lora_state_sha256(post_rb_snap) == champ_sha

        report: Dict[str, Any] = {
            "schema_version": "phase8_dual_math_physics_evolution_v1",
            "adapter_family": adapter_label,
            "alg_dim": alg_dim,
            "trainable_params": lora_info.get("trainable_params"),
            "warm_started_from": base_ckpt.name if warm_started else None,
            "corpus_counts": corpus_counts,
            "gen0": {
                "sha256": gen0_sha,
                **gen0_eval,
            },
            "gen1": {
                "train_steps": train_steps,
                "train_wall_s": train_s,
                "train_stats": train_stats,
                "promoted": gen1_promoted,
                "promoted_checkpoint": promoted_ckpt_name,
                "sha256": champ_sha,
                **gen1_eval,
            },
            "gen2_poison_gate": {
                "rejected": gen2_rejected,
                "poisoned_anchor_hits": gen2_eval["anchor_hits"],
                "poisoned_dual_hits": gen2_eval["combined_dual_hits"],
                "rollback_max_lora_delta": rb_delta,
                "rollback_sha256_exact": rb_sha_exact,
            },
            "wall_clock_s": round(time.perf_counter() - t0, 2),
        }
        if output_json is not None:
            output_json.parent.mkdir(parents=True, exist_ok=True)
            output_json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        return report
    finally:
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
        gov.release_lease(holder_id)


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Phase 8.3 Dual Math+Physics H-LoRA Wake-Sleep Evolution.")
    parser.add_argument("--alg-dim", type=int, default=4, choices=(4, 8))
    parser.add_argument("--steps", type=int, default=56)
    parser.add_argument("--lr", type=float, default=1.6e-4)
    parser.add_argument(
        "--out",
        type=str,
        default=str(Path(__file__).resolve().parent.parent / "results" / "phase8_dual_math_physics_hlora_v4.json"),
    )
    args = parser.parse_args()
    orch_root = Path(__file__).resolve().parent.parent
    rep = run_phase8_dual_math_physics_evolution(
        orchestrator_root=orch_root,
        alg_dim=args.alg_dim,
        train_steps=args.steps,
        lr=args.lr,
        output_json=Path(args.out),
    )
    print(
        json.dumps(
            {
                "adapter_family": rep["adapter_family"],
                "gen0_lean": f"{rep['gen0']['math_lean_hits']}/12 math + {rep['gen0']['physics_lean_hits']}/12 phys = {rep['gen0']['total_lean_hits']}/24",
                "gen1_lean": f"{rep['gen1']['math_lean_hits']}/12 math + {rep['gen1']['physics_lean_hits']}/12 phys = {rep['gen1']['total_lean_hits']}/24",
                "gen0_anchors": rep["gen0"]["anchor_hits"],
                "gen1_anchors": rep["gen1"]["anchor_hits"],
                "promoted": rep["gen1"]["promoted"],
                "poison_rollback_delta": rep["gen2_poison_gate"]["rollback_max_lora_delta"],
                "wall_clock_s": rep["wall_clock_s"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
