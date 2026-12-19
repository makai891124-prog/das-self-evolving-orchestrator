"""Comprehensive Live Unit, Formal Zero-Axiom, Adversarial Security, Governance,
and Hygiene Test Suite for `das-self-evolving-orchestrator`.
"""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from orchestrator.cycle_runner import run_six_hour_cycle
from orchestrator.evolution_ledger import EvolutionLedger
from orchestrator.hardware_lease_governor import HardwareLeaseGovernor, HostTelemetry
from orchestrator.portfolio_registry import (
    PORTFOLIO_SPECS,
    assert_path_allowed_for_evolution,
    resolve_portfolio_root,
    scan_portfolio_health,
)
from orchestrator.verifiers_and_harnesses import (
    scan_repo_hygiene,
    verify_code_with_cech_obstruction,
    verify_lean4_candidate,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestDASSelfEvolvingOrchestrator(unittest.TestCase):
    def test_01_portfolio_registry_discovers_all_18_sibling_repos_and_quarantines(self) -> None:
        self.assertEqual(len(PORTFOLIO_SPECS), 18)
        health = scan_portfolio_health()
        self.assertEqual(health["total_registered_repos"], 18)
        self.assertEqual(health["present_repos"], 18)
        self.assertGreaterEqual(health["lean4_suites_present"], 7)

        port_root = resolve_portfolio_root()
        # Secret & sealed vaults forbidden unconditionally
        with self.assertRaises(PermissionError):
            assert_path_allowed_for_evolution(port_root / "live_llm_state" / "admin_token.txt", port_root)
        with self.assertRaises(PermissionError):
            assert_path_allowed_for_evolution(
                port_root / "DAS-AGI" / "rust_live_llm" / "live_llm_state" / "fast_weights.json", port_root
            )
        with self.assertRaises(PermissionError):
            assert_path_allowed_for_evolution(
                port_root / "manhua-agi-roadmap-and-audits" / "manhua_agi_roadmap" / "sealed_eval" / "set_b_v3.json",
                port_root,
            )
        # Quarantined duplicate directories forbidden unconditionally
        for dup in ("quat_qec_sim", "manhua_agi_roadmap", "manhua_transfer_review"):
            with self.assertRaises(PermissionError):
                assert_path_allowed_for_evolution(port_root / dup / "README.md", port_root, for_mutation=False)
        # Upstream mirror `mathpy`: read allowed (`for_mutation=False`), write forbidden (`for_mutation=True`)
        assert_path_allowed_for_evolution(port_root / "mathpy" / "README.md", port_root, for_mutation=False)
        with self.assertRaises(PermissionError):
            assert_path_allowed_for_evolution(port_root / "mathpy" / "README.md", port_root, for_mutation=True)

    def test_02_hardware_lease_multi_holder_non_clobbering_and_thermal_breaker(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            gov = HardwareLeaseGovernor(Path(td) / "lease.sqlite3")
            healthy = HostTelemetry(
                total_ram_gib=31.6,
                free_ram_gib=17.5,
                gpu_name="RTX 4070 Ti SUPER",
                gpu_total_vram_mib=16376,
                gpu_used_vram_mib=2100,
                gpu_free_vram_mib=14276,
                gpu_temp_c=52,
                gpu_available=True,
            )
            self.assertFalse(gov.can_coexist("tier1_qwen7b_nf4", "tier2_qwen4_35b_hyperstream"))
            self.assertFalse(gov.can_coexist("tier2_qwen4_35b_hyperstream", "sleep_orthogonal_consolidation"))
            self.assertTrue(gov.can_coexist("tier0_quatso4_350m", "tier1_qwen7b_nf4"))

            ok1, msg1 = gov.acquire_lease("worker_35b", "tier2_qwen4_35b_hyperstream", telemetry=healthy)
            self.assertTrue(ok1, msg1)

            # Adversarial clobber check: `idle_cpu_audit` (0 MiB) coexists with `worker_35b` (13,900 MiB),
            # and MUST NOT clobber `worker_35b`'s 13,900 MiB reservation!
            ok_idle, _ = gov.acquire_lease("worker_audit", "idle_cpu_audit", telemetry=healthy)
            self.assertTrue(ok_idle)
            self.assertEqual(gov.current_status()["total_reserved_vram_mib"], 13900)

            # Third worker requesting `sleep_orthogonal_consolidation` (13,800 MiB) MUST still be blocked!
            ok_sleep, msg_sleep = gov.acquire_lease(
                "worker_sleep", "sleep_orthogonal_consolidation", telemetry=healthy
            )
            self.assertFalse(ok_sleep)
            self.assertIn("LEASE_BUSY_MUTUAL_EXCLUSION", msg_sleep)

            # Release audit worker -> 35B is STILL active, so 7B MUST still be blocked!
            gov.release_lease("worker_audit")
            ok2, msg2 = gov.acquire_lease("worker_7b", "tier1_qwen7b_nf4", telemetry=healthy)
            self.assertFalse(ok2)
            self.assertIn("LEASE_BUSY_MUTUAL_EXCLUSION", msg2)

            # Release 35B -> now 7B (5,600) + 350M (1,050) = 6,650 MiB CAN coexist, while another 35B is blocked!
            gov.release_lease("worker_35b")
            self.assertTrue(gov.acquire_lease("worker_7b", "tier1_qwen7b_nf4", telemetry=healthy)[0])
            self.assertTrue(gov.acquire_lease("worker_350m", "tier0_quatso4_350m", telemetry=healthy)[0])
            self.assertEqual(gov.current_status()["total_reserved_vram_mib"], 6650)
            self.assertFalse(gov.acquire_lease("worker_35b_2", "tier2_qwen4_35b_hyperstream", telemetry=healthy)[0])

            # Overheated GPU (> 82 C) MUST trigger circuit breaker!
            hot = HostTelemetry(
                total_ram_gib=31.6,
                free_ram_gib=17.5,
                gpu_name="RTX 4070 Ti SUPER",
                gpu_total_vram_mib=16376,
                gpu_used_vram_mib=2100,
                gpu_free_vram_mib=14276,
                gpu_temp_c=86,
                gpu_available=True,
            )
            gov.release_lease("worker_7b")
            gov.release_lease("worker_350m")
            ok_hot, msg_hot = gov.acquire_lease("worker_sleep", "sleep_orthogonal_consolidation", telemetry=hot)
            self.assertFalse(ok_hot)
            self.assertIn("CIRCUIT_BREAKER_GPU_OVERHEAT", msg_hot)

    def test_03_cech_obstruction_ast_firewall_and_zero_hidden_exfiltration(self) -> None:
        # 1. Malicious imports, `globals()`/`getattr()` reflection, and dunder `__del__` blocked
        for attack_src in (
            "import subprocess\ndef f(x): return x",
            "def f(x): return globals()['x']",
            "def f(x): return getattr(x, 'real')",
            "class DummyObj:\n    def __del__(self): print('leak')\ndef f(x): return x",
        ):
            rec = verify_code_with_cech_obstruction(
                attack_src,
                "f",
                [{"id": "p1", "args": [1], "expected": 1}],
                [],
                [{"id": "h1", "args": [2], "expected": "ULTRA_SECRET_EXPECTED_778899"}],
            )
            self.assertFalse(rec.passed_all)
            self.assertIn("REJECTED_AST_FIREWALL", rec.verdict)
            self.assertNotIn("ULTRA_SECRET_EXPECTED_778899", " ".join(rec.failed_case_diagnostics))

        # 2. Candidate passes public + probes, fails hidden holdout -> hidden expected answer NEVER appears in diagnostics!
        secret_ans = "ULTRA_SECRET_HOLDOUT_994411"
        partial_fn = "def f(x):\n    return 'ok' if x < 10 else 'wrong'\n"
        hid_fail = verify_code_with_cech_obstruction(
            partial_fn,
            "f",
            public_cases=[{"id": "p1", "args": [1], "expected": "ok"}],
            adversarial_probe_cases=[{"id": "e1", "args": [5], "expected": "ok"}],
            hidden_cases=[{"id": "h1", "args": [99], "expected": secret_ans}],
        )
        self.assertFalse(hid_fail.passed_all)
        self.assertTrue(hid_fail.public_passed and hid_fail.probes_passed and (not hid_fail.hidden_passed))
        self.assertNotIn(secret_ans, " ".join(hid_fail.failed_case_diagnostics))

        # 3. Passes public cases, fails adversarial edge probe -> non-zero Cech obstruction!
        naive_loop = (
            "def exact_mod_inverse(a, m):\n"
            "    for x in range(1, m):\n"
            "        if (a * x) % m == 1:\n"
            "            return x\n"
            "    raise ValueError('no inv')\n"
        )
        obs = verify_code_with_cech_obstruction(
            naive_loop,
            "exact_mod_inverse",
            public_cases=[{"id": "pub1", "args": [3, 11], "expected": 4}],
            adversarial_probe_cases=[{"id": "prb_m1", "args": [7, 1], "expected": 0}],
            hidden_cases=[{"id": "hid1", "args": [0, 1], "expected": 0}],
        )
        self.assertTrue(obs.public_passed)
        self.assertFalse(obs.probes_passed)
        self.assertTrue(obs.has_cech_obstruction)
        self.assertEqual(obs.verdict, "CECH_OBSTRUCTION_ESCALATE")

    def test_04_live_lean436_signature_lock_and_anti_spoofing(self) -> None:
        # 1. Comment-smuggled `-- /-\nsorry\n-- -/` MUST be caught by single-pass lexer!
        smuggled = "theorem bad_smuggle : 1 = 2 := by\n-- /-\n  sorry\n-- -/\n"
        r_smug = verify_lean4_candidate(smuggled, "bad_smuggle", expected_signature="1 = 2", require_literal_zero_axioms=True)
        self.assertFalse(r_smug.passed)
        self.assertIn("FORBIDDEN_LEAN_TOKEN", r_smug.diagnostics)

        # 2. `#eval` axiom-output spoofing MUST be blocked!
        spoof_eval = (
            "theorem t_spoof (n : Nat) : n + 0 = n := rfl\n"
            "#eval IO.println \"'t_spoof' does not depend on any axioms\"\n"
        )
        r_spoof = verify_lean4_candidate(
            spoof_eval,
            "t_spoof",
            expected_signature="∀ (n : Nat), n + 0 = n",
            require_literal_zero_axioms=True,
        )
        self.assertFalse(r_spoof.passed)
        self.assertIn("FORBIDDEN_LEAN_TOKEN", r_spoof.diagnostics)

        # 3. Statement-rewriting attack (`theorem add_zero_right_nat : True := trivial`) MUST fail signature check!
        rewritten = "theorem add_zero_right_nat : True := trivial\n"
        r_rew = verify_lean4_candidate(
            rewritten,
            "add_zero_right_nat",
            expected_signature="∀ (n : Nat), n + 0 = n",
            require_literal_zero_axioms=True,
        )
        self.assertFalse(r_rew.passed)

        # 4. Genuine proof matching `expected_signature` (even with renamed binder `k`) at literal zero axioms `[]` MUST pass!
        good_zero = verify_lean4_candidate(
            "theorem add_zero_right_nat (k : Nat) : k + 0 = k := rfl",
            theorem_name="add_zero_right_nat",
            expected_signature="∀ (n : Nat), n + 0 = n",
            require_literal_zero_axioms=True,
        )
        self.assertTrue(good_zero.passed, good_zero.diagnostics)
        self.assertEqual(good_zero.axiom_tier, "LITERAL_ZERO_AXIOM")
        self.assertEqual(good_zero.axioms_used, [])

    def test_05_local_first_3_stall_sqlite_quota_and_non_bypassability(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ledger = EvolutionLedger(Path(td) / "ledger.sqlite3", max_teacher_quota_per_cycle=1)
            seeded = ledger.seed_frontier_backlog(max_mathpy_challenges=5)
            self.assertEqual(seeded["inserted_mathpy"], 5)

            # Premature teacher escalation at 0 stalls MUST be blocked!
            early = ledger.submit_candidate_and_verify(
                cycle_id="C1",
                task_id="CODE-CECH-002",
                origin="budgeted_cloud_teacher",
                candidate_artifact="def exact_mod_inverse(a, m): return 0",
            )
            self.assertFalse(early["accepted"])
            self.assertIn("LOCAL_FIRST_ENFORCED", early["verdict"])

            # 3 consecutive failing local attempts -> transitions to PENDING_TEACHER_ESCALATION
            broken_local = "def exact_mod_inverse(a, m):\n    return -1\n"
            for expected_stall in (1, 2, 3):
                r = ledger.submit_candidate_and_verify(
                    cycle_id="C1",
                    task_id="CODE-CECH-002",
                    origin="local_7b",
                    candidate_artifact=broken_local,
                )
                self.assertFalse(r["accepted"])
                self.assertEqual(r["consecutive_local_stalls"], expected_stall)
            self.assertEqual(r["new_status"], "PENDING_TEACHER_ESCALATION")

            # Buggy teacher solution MUST STILL BE REJECTED by external verifier (zero trajectories added!)
            bad_teacher = ledger.submit_candidate_and_verify(
                cycle_id="C1",
                task_id="CODE-CECH-002",
                origin="budgeted_cloud_teacher",
                candidate_artifact=broken_local,
            )
            self.assertFalse(bad_teacher["accepted"])
            self.assertEqual(ledger.ledger_snapshot()["verified_trajectories_count"], 0)

            # Even if caller passes forged `teacher_used_this_cycle=0`, SQLite sees 1 attempt in `C1` and blocks!
            forged_quota_call = ledger.submit_candidate_and_verify(
                cycle_id="C1",
                task_id="CODE-CECH-002",
                origin="budgeted_cloud_teacher",
                candidate_artifact=broken_local,
                teacher_used_this_cycle=0,
            )
            self.assertFalse(forged_quota_call["accepted"])
            self.assertIn("TEACHER_QUOTA_EXHAUSTED", forged_quota_call["verdict"])

            # Statement-rewritten Lean proof from teacher on a 3-stalled Lean task MUST ALSO be rejected!
            for _ in range(3):
                ledger.submit_candidate_and_verify(
                    cycle_id="C2",
                    task_id="LEAN-ZEROAX-002",
                    origin="local_7b",
                    candidate_artifact="theorem v4_subgroup_mobius_sum_zero : 1 = 2 := rfl",
                )
            fake_lean_teacher = ledger.submit_candidate_and_verify(
                cycle_id="C2",
                task_id="LEAN-ZEROAX-002",
                origin="budgeted_cloud_teacher",
                candidate_artifact="theorem v4_subgroup_mobius_sum_zero : True := trivial",
            )
            self.assertFalse(fake_lean_teacher["accepted"])

            # Sound teacher solution in fresh cycle `C3` passes external verifier and records trajectory!
            with ledger._connect() as conn:
                spec = json.loads(
                    conn.execute("SELECT spec_json FROM frontier_tasks WHERE task_id = 'CODE-CECH-002'").fetchone()[0]
                )
            good_teacher = ledger.submit_candidate_and_verify(
                cycle_id="C3",
                task_id="CODE-CECH-002",
                origin="budgeted_cloud_teacher",
                candidate_artifact=spec["reference_baseline_patch"],
            )
            self.assertTrue(good_teacher["accepted"], good_teacher)
            self.assertEqual(good_teacher["new_status"], "VERIFIED_SOLVED")
            self.assertEqual(ledger.ledger_snapshot()["verified_trajectories_count"], 1)

    def test_06_end_to_end_six_hour_cycle_honest_probe_provenance_and_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_orch = Path(td) / "orch"
            tmp_orch.mkdir()
            rec = run_six_hour_cycle(orchestrator_root=tmp_orch, max_tasks_per_cycle=4)
            self.assertEqual(len(rec["receipt_sha256"]), 64)
            self.assertEqual(rec["summary"]["backlog_seeded"]["inserted_mathpy"], 25)
            self.assertTrue(rec["summary"]["sibling_smoke_all_passed"])
            # When loopback LLMs are offline, reference probes verify all 4 tasks without polluting model trajectories!
            snap = rec["summary"]["ledger_snapshot"]
            if not any(rec["summary"]["loopback_llm_servers"].values()):
                self.assertEqual(snap["harness_reference_probes_passed"], 4)
                self.assertEqual(snap["verified_trajectories_count"], 0)
            self.assertTrue((tmp_orch / "ledger" / "latest_cycle_receipt.json").is_file())
            self.assertTrue((tmp_orch / "ledger" / "LATEST_CYCLE_BRIEFING.md").is_file())

    def test_07_lean_governance_receipt_and_repo_hygiene(self) -> None:
        receipt_path = REPO_ROOT / "ledger" / "lean4_governance_build_and_axioms.txt"
        self.assertTrue(receipt_path.is_file(), "Missing lean4_governance_build_and_axioms.txt receipt")
        txt = receipt_path.read_text(encoding="utf-8")
        self.assertIn("exit_code: 0", txt)
        self.assertNotIn("depends on axioms:", txt)
        ax_lines = [ln for ln in txt.splitlines() if ln.startswith("'DASOrchestrator.")]
        self.assertEqual(len(ax_lines), 12)
        for ln in ax_lines:
            self.assertTrue(ln.endswith("does not depend on any axioms"), ln)

        hyg = scan_repo_hygiene(REPO_ROOT)
        self.assertTrue(hyg["clean"], f"Hygiene failure: {hyg}")

    def test_08_phase1_to_phase4_formal_and_neural_acceptance_artifacts(self) -> None:
        p4_path = REPO_ROOT / "results" / "phase4_final_acceptance_report.json"
        if not p4_path.is_file():
            self.skipTest("Phase 4 final acceptance report not yet generated")

        p4 = json.loads(p4_path.read_text(encoding="utf-8"))
        self.assertTrue(p4["all_autonomous_acceptance_gates_passed"], p4)
        self.assertTrue(p4["hygiene_clean"])

        # Verify >= 30 newly discovered literal zero-axiom Lean 4.36.0 theorems
        receipt_txt = (REPO_ROOT / "ledger" / "lean4_governance_build_and_axioms.txt").read_text(encoding="utf-8")
        disc_lines = [ln for ln in receipt_txt.splitlines() if ln.startswith("'DASDiscovered.")]
        self.assertGreaterEqual(len(disc_lines), 30)
        for ln in disc_lines:
            self.assertTrue(ln.endswith("does not depend on any axioms"), ln)

        # Verify promoted 4x H-LoRA (7B) and SVD Null-Space Orthogonal (350M) checkpoints exist on disk
        from orchestrator.local_llm_engine import default_promoted_quatso4_adapter_path

        hlora_pt = REPO_ROOT / "checkpoints" / "promoted_H-LoRA_r16_qwen25_7b_v2.pt"
        qso4_pt = default_promoted_quatso4_adapter_path(REPO_ROOT)
        self.assertTrue(hlora_pt.is_file(), "Missing promoted 7B H-LoRA checkpoint")
        self.assertTrue(qso4_pt.is_file(), "Missing promoted 350M orthogonal checkpoint")

        # Verify Phase 1 (>= 66.7% & >= +5 pp), Phase 3A (>= +15 pp & 0.0 rollback), Phase 3B (>= 12/14 blind rewrite)
        self.assertGreaterEqual(p4["phase1_code_evolution"]["mean_gen1_cech_evolved_pct"], 66.67)
        self.assertGreaterEqual(p4["phase1_code_evolution"]["mean_net_gain_pp"], 5.0)
        self.assertGreaterEqual(p4["phase3a_hlora_7b"]["unseen_gain_pp"], 15.0)
        self.assertEqual(p4["phase3a_hlora_7b"]["rollback_max_lora_delta"], 0.0)
        self.assertEqual(p4["phase3b_quatso4_350m"]["anchor_violations"], 0)
        self.assertEqual(p4["phase3c_continual_plasticity"]["overlap_pct"], 0.0)

    def test_09_phase5_100_zero_axiom_functorial_bridges_and_credibility_report(self) -> None:
        receipt_txt = (REPO_ROOT / "ledger" / "lean4_governance_build_and_axioms.txt").read_text(encoding="utf-8")
        self.assertIn("exit_code: 0", receipt_txt)
        self.assertNotIn("depends on axioms:", receipt_txt)
        zero_lines = [ln for ln in receipt_txt.splitlines() if ln.endswith("does not depend on any axioms")]
        bridge_lines = [ln for ln in zero_lines if ln.startswith("'DASFunctorialBridges.")]
        self.assertGreaterEqual(len(zero_lines), 100)
        self.assertEqual(len(bridge_lines), 52)

        p5_path = REPO_ROOT / "results" / "phase5_cross_domain_discovery_and_credibility.json"
        self.assertTrue(p5_path.is_file(), "Missing phase5_cross_domain_discovery_and_credibility.json")
        p5 = json.loads(p5_path.read_text(encoding="utf-8"))
        self.assertFalse(p5["external_human_verification_required"])
        self.assertTrue(p5["all_autonomous_gates_passed"])
        self.assertEqual(p5["credibility_tier_counts"]["TIER-1_LOCKED_ZERO_AXIOM_LEAN_THEOREMS"], 52)
        self.assertEqual(p5["credibility_tier_counts"]["TIER-0_FALSIFIED_COUNTEREXAMPLE_LOCKED"], 15)
        self.assertTrue((REPO_ROOT / "docs" / "CROSS_DOMAIN_CREDIBILITY_REPORT.md").is_file())
        self.assertTrue((REPO_ROOT / "figures" / "fig4_functorial_bridges_and_credibility.png").is_file())

    def test_10_phase5_five_dual_path_solvers_and_15_counterexamples(self) -> None:
        from orchestrator.phase5_functorial_cross_domain_discovery import (
            run_bridge_b1_dual_path_solver,
            run_bridge_b2_dual_path_solver,
            run_bridge_b3_dual_path_solver,
            run_bridge_b4_dual_path_solver,
            run_bridge_b5_dual_path_solver,
            verify_all_15_falsified_conjectures,
        )

        b1 = run_bridge_b1_dual_path_solver()
        b2 = run_bridge_b2_dual_path_solver()
        b3 = run_bridge_b3_dual_path_solver()
        b4 = run_bridge_b4_dual_path_solver()
        b5 = run_bridge_b5_dual_path_solver()
        for res in (b1, b2, b3, b4, b5):
            self.assertTrue(res["dual_path_exact_agreement"], res)
        fals = verify_all_15_falsified_conjectures(b1, b2, b3, b4, b5)
        self.assertEqual(len(fals), 15)
        self.assertTrue(all(x["verified_refuted"] for x in fals))

    def test_11_phase6_144_zero_axiom_uncertainty_and_hash_randomness(self) -> None:
        receipt_txt = (REPO_ROOT / "ledger" / "lean4_governance_build_and_axioms.txt").read_text(encoding="utf-8")
        self.assertIn("exit_code: 0", receipt_txt)
        self.assertNotIn("depends on axioms:", receipt_txt)
        zero_lines = [ln for ln in receipt_txt.splitlines() if ln.endswith("does not depend on any axioms")]
        p6_lines = [ln for ln in zero_lines if ln.startswith("'DASUncertaintyHash.")]
        self.assertEqual(len(zero_lines), 144)
        self.assertEqual(len(p6_lines), 44)

        p6_path = REPO_ROOT / "results" / "phase6_uncertainty_and_hash_randomness.json"
        self.assertTrue(p6_path.is_file(), "Missing phase6_uncertainty_and_hash_randomness.json")
        p6 = json.loads(p6_path.read_text(encoding="utf-8"))
        self.assertFalse(p6["external_human_verification_required"])
        self.assertTrue(p6["all_autonomous_gates_passed"])
        self.assertEqual(p6["paper_analyzed"]["arxiv_id"], "2612.15100")
        self.assertEqual(p6["credibility_tier_counts"]["TIER-1_LOCKED_ZERO_AXIOM_LEAN_THEOREMS"], 44)
        self.assertEqual(p6["credibility_tier_counts"]["TIER-0_FALSIFIED_COUNTEREXAMPLE_LOCKED"], 12)
        self.assertTrue((REPO_ROOT / "docs" / "UNCERTAINTY_AND_HASH_RANDOMNESS_REPORT.md").is_file())
        self.assertTrue((REPO_ROOT / "figures" / "fig5_hash_randomness_and_uncertainty_origins.png").is_file())

    def test_12_phase6_four_dual_path_solvers_and_12_counterexamples(self) -> None:
        from orchestrator.phase6_uncertainty_and_hash_randomness import (
            build_phase6_credibility_catalog,
            check_phase6_promotion,
            run_pillar_u1_dual_path_solver,
            run_pillar_u2_dual_path_solver,
            run_pillar_u3_dual_path_solver,
            run_pillar_u4_dual_path_solver,
            verify_all_12_falsified_conjectures,
        )

        u1 = run_pillar_u1_dual_path_solver()
        u2 = run_pillar_u2_dual_path_solver()
        u3 = run_pillar_u3_dual_path_solver()
        u4 = run_pillar_u4_dual_path_solver()
        for res in (u1, u2, u3, u4):
            self.assertTrue(res["dual_path_exact_agreement"], res)
        so3_res = u4["submatrix_rank_nullity_min_support"]["SO3_T3_over_Q"]
        self.assertEqual(so3_res["det_T3"], 15625)
        self.assertTrue(so3_res["gram_625_I3"])
        self.assertTrue(so3_res["coordinate_indecomposable"])
        # Non-bypassable TIER-0 precedence even when physical/crypto flag is True:
        self.assertEqual(check_phase6_promotion(True, False, True, True), "TIER-0_FALSIFIED_COUNTEREXAMPLE_LOCKED")
        self.assertEqual(check_phase6_promotion(True, True, False, True), "TIER-0_FALSIFIED_COUNTEREXAMPLE_LOCKED")
        self.assertEqual(check_phase6_promotion(True, True, True, True), "TIER-3_PHYSICAL_AND_ASYMPTOTIC_SCOPE_BOUNDARY")
        self.assertEqual(check_phase6_promotion(True, True, True, False), "TIER-1_LOCKED_ZERO_AXIOM_THEOREM")
        self.assertEqual(check_phase6_promotion(False, True, True, False), "TIER-2_EXACT_COMPUTATIONAL_VERIFIED")
        cat = build_phase6_credibility_catalog()
        self.assertEqual(len(cat), 10)
        self.assertTrue(all(x["gate_verified_by_check_phase6_promotion"] for x in cat))
        fals = verify_all_12_falsified_conjectures(u1, u2, u3, u4)
        self.assertEqual(len(fals), 12)
        self.assertTrue(all(x["verified_refuted"] for x in fals))

    def test_13_phase7_goldbach_harvester_formalizer_and_disjointness(self) -> None:
        from orchestrator.goldbach_trajectory_harvester import (
            KERNEL_GRADABLE_FORMAL_HOLDOUT,
            Phase0GenesisCard,
            extract_lean_declarations,
        )
        from orchestrator.local_hierarchical_formalizer import (
            Tier0FormalRouter,
            grade_red_blue_verdict,
            run_ci_static_preflight,
            verify_lean_batch_parallel,
        )
        from orchestrator.phase7_formal_hlora_evolution import build_formal_evolution_corpus

        # 1) Phase-0 Genesis Card schema roundtrip
        card = Phase0GenesisCard(
            problem_id="L-test-sample",
            desk="quantum-problems",
            title="Test Genesis Card",
            why_humanity_posed_it="Entanglement vs combinatorial design boundary",
            obstruction_bridge="B5_ORBIT_ENTROPY_DESIGN",
            red_team_audit="Clean pre-flight",
            verdict="STRONG_GO_PROVE",
            reusable_tool_target="das_math_toolkit.wavefront_ci_dag",
            preferred_compute_path="local_24t",
        )
        self.assertEqual(card.to_dict()["verdict"], "STRONG_GO_PROVE")

        # 2) Lean declaration harvester + CI static preflight guard
        sample_lean = "import Init\n\ntheorem add_z (n : Nat) : n + 0 = n := by\n  rfl\n"
        decls = extract_lean_declarations(sample_lean, "lean/Conjectures/Cuts/Sample.lean")
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["topic_family"], "Cuts.WeakFRegularLocalizationRefute")
        self.assertTrue(run_ci_static_preflight(sample_lean).ok)
        self.assertFalse(run_ci_static_preflight("import Init\r\ntheorem x : True := by sorry\n").ok)

        # 3) Parallel Lean 4.36.0 external verification on real holdout signatures (sanity proof)
        t0 = KERNEL_GRADABLE_FORMAL_HOLDOUT[0]
        t1 = KERNEL_GRADABLE_FORMAL_HOLDOUT[1]
        recs = verify_lean_batch_parallel(
            [t0, t1],
            [
                "```lean\ntheorem xor_self_cancel_bool (a b : Bool) : xor (xor a b) b = a := by\n  cases a <;> cases b <;> rfl\n```",
                "```lean\ntheorem xor_comm_bool (a b : Bool) : xor a b = xor b a := by\n  cases a <;> cases b <;> rfl\n```",
            ],
            max_workers=2,
        )
        self.assertTrue(all(r.passed and r.axiom_tier == "LITERAL_ZERO_AXIOM" for r in recs), recs)

        # 4) Frozen dataset manifest & strict train/holdout zero-leakage assertion
        manifest_path = REPO_ROOT / "datasets" / "goldbach_formal_manifest_v1.json"
        self.assertTrue(manifest_path.is_file(), "Missing frozen goldbach_formal_manifest_v1.json")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["file_leakage_overlap_count"], 0)
        self.assertGreaterEqual(manifest["files_scanned"], 500)

        train_jsonl = REPO_ROOT / "datasets" / "goldbach_formal_train_v1.jsonl"
        corpus, counts = build_formal_evolution_corpus(train_jsonl)
        self.assertGreater(counts["interleaved_total"], 40)
        router = Tier0FormalRouter(train_jsonl)
        self.assertGreater(len(router.train_records), 100)
        self.assertTrue(grade_red_blue_verdict("VERDICT=HARD_NO_GO_MISSING_HYPOTHESIS. Open.", "HARD_NO_GO_MISSING_HYPOTHESIS"))
        self.assertFalse(grade_red_blue_verdict("VERDICT=STRONG_GO_PROVE.", "HARD_NO_GO_MISSING_HYPOTHESIS"))

    def test_14_phase7_autonomous_master_daemon_heartbeat_and_rotation(self) -> None:
        from orchestrator.autonomous_master_daemon import (
            SelfHealingHeartbeatSupervisor,
            _extract_first_json_object,
        )

        # Verify JSON extraction with warning preamble
        raw = 'Warning: something\n{"lease_id": 99999, "gap": "L-test", "task_closed": false}\ntrailer'
        obj = _extract_first_json_object(raw)
        self.assertIsNotNone(obj)
        assert obj is not None
        self.assertEqual(obj["lease_id"], 99999)

        # Verify blocked-gap filtering reads phase0_genesis_cards_v1.json cleanly
        with tempfile.TemporaryDirectory(prefix="das_hb_test_") as td:
            td_p = Path(td)
            sup = SelfHealingHeartbeatSupervisor(
                orchestrator_root=REPO_ROOT,
                goldbach_work_dir=None,
                lease_state_path=td_p / "lease.json",
                heartbeat_log_path=td_p / "hb.log",
            )
            blocked = sup._load_blocked_gaps()
            self.assertIn("L-log-rank-srr-cancel", blocked)
            self.assertIn("L-triangle-log-saving-lx3", blocked)
            sup._save_lease_state(12345, "L-demo-open", "demo")
            loaded = sup._load_lease_state()
            self.assertEqual(loaded["lease_id"], 12345)
            self.assertEqual(loaded["gap"], "L-demo-open")
            st = sup.tick_once()
            self.assertFalse(st["enabled"])

    def test_15_phase7_quantum_formal_twin_and_qiskit_oracle(self) -> None:
        import numpy as np
        import torch

        from orchestrator.phase7_quantum_formal_ablation import (
            apply_structured_layer_pruning,
            compute_156q_heron_pruning_scores,
            load_heron156_twin_profile,
            verify_qiskit_ising_qaoa_cross_oracle,
        )
        from orchestrator.portfolio_registry import resolve_portfolio_root

        twin = load_heron156_twin_profile(resolve_portfolio_root())
        self.assertEqual(int(twin.get("num_qubits", 0)), 156)

        # Synthetic 16-layer quaternion H-LoRA state dict for fast deterministic CPU check
        gen = torch.Generator().manual_seed(2026)
        fake_state = {}
        for i in range(16):
            pref = f"model.layers.{i // 4}.self_attn.{('q','k','v','o')[i % 4]}_proj"
            fake_state[f"{pref}.A"] = torch.randn(4, 16, 4, generator=gen) * (0.1 + 0.05 * i)
            fake_state[f"{pref}.B"] = torch.randn(16, 4, 4, generator=gen) * (0.1 + 0.05 * i)

        prefixes, l1_scores, q_scores, eff_field, q_meta = compute_156q_heron_pruning_scores(fake_state, twin)
        self.assertEqual(len(prefixes), 16)
        self.assertEqual(len(l1_scores), 16)
        self.assertEqual(len(q_scores), 16)
        self.assertEqual(q_meta["mapped_layers_to_qubits"], 16)

        # Exact Qiskit 2.6 vs pure-NumPy 8-qubit Ising-QAOA cross-oracle check (< 1e-12)
        qa = q_meta["qiskit_8q_cross_oracle"]
        if qa.get("qiskit_available"):
            self.assertTrue(qa["exact_cross_oracle_passed"], qa)
            self.assertLess(qa["max_prob_discrepancy"], 1e-12)
        # Direct standalone call on random 6-qubit Ising coupling matrix
        rng = np.random.default_rng(7)
        h6 = rng.uniform(0.0, 1.0, size=6)
        j6 = rng.uniform(-0.3, 0.3, size=(6, 6))
        j6 = 0.5 * (j6 + j6.T)
        np.fill_diagonal(j6, 0.0)
        qa6 = verify_qiskit_ising_qaoa_cross_oracle(h6, j6, n_q=6)
        if qa6.get("qiskit_available"):
            self.assertTrue(qa6["exact_cross_oracle_passed"], qa6)

        # Structured pruning zeroes exact 25% of wrapped quaternion layers (4 of 16)
        pruned, k_pruned = apply_structured_layer_pruning(fake_state, prefixes, q_scores, 0.25)
        self.assertEqual(k_pruned, 4)
        zero_layers = sum(
            1 for p in prefixes if float(pruned[f"{p}.A"].abs().sum()) == 0.0 and float(pruned[f"{p}.B"].abs().sum()) == 0.0
        )
        self.assertEqual(zero_layers, 4)

    def test_16_phase9_cev_points_invariance_and_contour_ledger(self) -> None:
        from orchestrator.capability_problem_capturer import (
            CEVWeights,
            build_dual_domain_candidate_pool,
            capture_and_rank_problems,
        )
        from orchestrator.gap_contour_transfer_engine import (
            append_contour_card,
            build_problem_contour_card,
            compile_cross_domain_transfer_graph,
            compile_v5_contrast_curriculum_from_ledger,
            load_contour_ledger,
            seed_historical_contour_ledger,
            verify_ledger_integrity,
        )

        # 1. CEVWeights hard-forbids non-zero points weight
        with self.assertRaises(ValueError):
            CEVWeights(points_weight=0.1)

        # 2. Seed and cryptographically verify hash-chained ledger in temp dir
        with tempfile.TemporaryDirectory() as td:
            tmp_ledger = Path(td) / "problem_contour_ledger_v1.jsonl"
            seed_res = seed_historical_contour_ledger(tmp_ledger)
            self.assertGreaterEqual(seed_res["total_entries"], 16)
            self.assertTrue(seed_res["integrity"]["valid"])

            cards = load_contour_ledger(tmp_ledger)
            # 3. Strict 0.0 points invariance: mutating points across orders of magnitude must NOT alter scores or ranks
            pool_a = build_dual_domain_candidate_pool(Path(__file__).resolve().parents[1])
            pool_b = []
            for idx, item in enumerate(pool_a):
                mut = dict(item)
                mut["points"] = 1000000 if idx % 2 == 0 else 1
                mut["score_hint"] = 1 if idx % 2 == 0 else 999999
                pool_b.append(mut)

            rank_a = capture_and_rank_problems(pool_a, ledger_cards=cards)
            rank_b = capture_and_rank_problems(pool_b, ledger_cards=cards)
            self.assertEqual(rank_a["points_weight"], 0.0)
            self.assertEqual(rank_a["receipt_sha256"], rank_b["receipt_sha256"])
            self.assertEqual(
                [x["problem_id"] for x in rank_a["ranked_queue"]],
                [x["problem_id"] for x in rank_b["ranked_queue"]],
            )

            # 4. Cross-domain transfer discovery & v5 contrast curriculum compilation
            edges = compile_cross_domain_transfer_graph(cards, external_candidates=pool_a)
            self.assertGreater(len(edges), 0)
            self.assertTrue(any(e["cross_disciplinary"] for e in edges))
            curr = compile_v5_contrast_curriculum_from_ledger(cards)
            self.assertEqual(len(curr), len(cards))
            self.assertTrue(any(x["verdict"] == "HARD_NO_GO" for x in curr))

            # 5. Tamper detection on hash chain
            new_card = build_problem_contour_card(
                problem_id="probe_temp_refuted",
                domain="math",
                desk="oeis",
                title="Temporary Refutation Probe",
                description="Explicit finite counterexample witness for recurrence.",
                outcome="REFUTED",
                gap_contour_diagnosis="Counterexample found constructively.",
            )
            append_contour_card(tmp_ledger, new_card)
            self.assertTrue(verify_ledger_integrity(tmp_ledger)["valid"])
            tampered = tmp_ledger.read_text(encoding="utf-8").replace("Temporary Refutation Probe", "Tampered Probe")
            tmp_ledger.write_text(tampered, encoding="utf-8")
            self.assertFalse(verify_ledger_integrity(tmp_ledger)["valid"])

    def test_17_phase10_true_autonomous_daemon_and_session_hook(self) -> None:
        import importlib.util

        from orchestrator.autonomous_master_daemon import (
            DAEMON_VERSION,
            compute_daemon_code_fingerprint,
            evaluate_evolution_triggers,
            resolve_best_promoted_adapter,
        )

        # 1. Dynamic champion adapter discovery MUST pick v5_cognitive_core (or higher) over v3/v4
        best = resolve_best_promoted_adapter(REPO_ROOT)
        self.assertTrue(
            any(tag in Path(best).name for tag in ("v5_cognitive_core", "v6_cognitive_core", "v7_cognitive_core")),
            f"Unexpected champion adapter: {best}",
        )
        self.assertEqual(DAEMON_VERSION, "3.5.0")

        # 2. Code fingerprint determinism
        fp1 = compute_daemon_code_fingerprint(REPO_ROOT)
        fp2 = compute_daemon_code_fingerprint(REPO_ROOT)
        self.assertEqual(fp1, fp2)
        self.assertEqual(len(fp1), 16)

        # 3. Multi-source anti-deadlock trigger logic (Math OR Physics OR Contour OR Flag)
        wm = {"goldbach_files": 506, "physics_files": 4, "contour_cards": 33}
        trig0, _, _ = evaluate_evolution_triggers(wm, 506, 4, 33, force_flag=False)
        self.assertFalse(trig0)
        trig_phys, r_phys, _ = evaluate_evolution_triggers(wm, 506, 5, 33, force_flag=False)
        self.assertTrue(trig_phys)
        self.assertIn("physics_delta=1", r_phys)
        trig_cnt, r_cnt, _ = evaluate_evolution_triggers(wm, 506, 4, 36, force_flag=False)
        self.assertTrue(trig_cnt)
        self.assertIn("contour_delta=3", r_cnt)
        trig_flag, r_flag, _ = evaluate_evolution_triggers(wm, 506, 4, 33, force_flag=True)
        self.assertTrue(trig_flag)
        self.assertEqual(r_flag, "manual_or_agent_signal_flag")

        # 4. SessionStart lifecycle hook protojson schema & never-forget artifacts exist
        self.assertTrue((REPO_ROOT / "AGENTS.md").is_file())
        self.assertTrue((REPO_ROOT / ".agents" / "hooks.json").is_file())
        self.assertTrue(
            (REPO_ROOT / ".agents" / "skills" / "das-autonomous-evolution-loop" / "SKILL.md").is_file()
        )
        hook_cfg = json.loads((REPO_ROOT / ".agents" / "hooks.json").read_text(encoding="utf-8"))
        self.assertIn("das-loop-health-probe", hook_cfg)
        self.assertIn("SessionStart", hook_cfg["das-loop-health-probe"])

        probe_path = REPO_ROOT / "scripts" / "session_start_loop_probe.py"
        spec = importlib.util.spec_from_file_location("session_start_loop_probe", str(probe_path))
        mod = importlib.util.module_from_spec(spec)
        assert spec is not None and spec.loader is not None
        spec.loader.exec_module(mod)
        payload = mod.build_session_start_probe_payload(REPO_ROOT)
        self.assertIn("injectSteps", payload)
        self.assertIsInstance(payload["injectSteps"], list)
        self.assertGreaterEqual(len(payload["injectSteps"]), 1)
        sys_msg = payload["injectSteps"][0]["systemMessage"]["systemMessage"]
        self.assertIn("DAS Autonomous Evolution Loop", sys_msg)
        self.assertIn("CEV Top-3", sys_msg)

    def test_18_v350_deep_loop_fixes_aliases_and_live_harvest(self) -> None:
        from orchestrator.autonomous_master_daemon import (
            _audit_verified_lean_archives,
            _run_quantum_twin_cross_oracle,
        )
        from orchestrator.capability_problem_capturer import (
            build_dual_domain_candidate_pool,
            score_problem_cev,
        )
        from orchestrator.gap_contour_transfer_engine import load_contour_ledger
        from orchestrator.phase9_cognitive_core_hlora_v5 import (
            _resolve_champion_and_next_version,
            harvest_live_verified_lean_deltas,
        )
        from orchestrator.portfolio_registry import resolve_portfolio_root

        # 1. Canonical alias matching demotes already-proved PHYS-P9-01..04 pool items cleanly
        ledger_cards = load_contour_ledger(REPO_ROOT / "datasets" / "problem_contour_ledger_v1.jsonl")
        pool = build_dual_domain_candidate_pool(REPO_ROOT)
        by_id = {c["problem_id"]: c for c in pool}
        self.assertIn("physlib-issue-2003-symplectic-canonical-transformations", by_id)
        sc_438 = score_problem_cev(by_id["physlib-issue-438-pati-salam-gauge-anomaly"], ledger_cards=ledger_cards)
        self.assertEqual(sc_438["wall_reason"], "already_proved")
        self.assertEqual(sc_438["axes_breakdown"]["redundant_wall_penalty"], 0.85)

        # 2. Champion-chaining resolver NEVER hardcodes v4 regression
        champ, next_v = _resolve_champion_and_next_version(REPO_ROOT, "H-LoRA")
        self.assertIsNotNone(champ)
        self.assertGreaterEqual(next_v, 6)

        # 3. Live verified Lean harvester extracts real sorry-free theorems from PhyslibAlpha & toolkit M24-M27
        live_items = harvest_live_verified_lean_deltas(REPO_ROOT, max_per_source=4)
        self.assertGreaterEqual(len(live_items), 4)
        for it in live_items:
            self.assertNotIn("sorry", it["answer"])

        # 4. Archive sorry audit & Qiskit 6Q Heron twin cross-oracle
        arch = _audit_verified_lean_archives(REPO_ROOT)
        self.assertTrue(arch["clean"], arch)
        self.assertGreaterEqual(arch["counts"]["physlib_alpha_verified"], 5)
        qo = _run_quantum_twin_cross_oracle(resolve_portfolio_root())
        if qo.get("qiskit_available"):
            self.assertTrue(qo["exact_cross_oracle_passed"], qo)


if __name__ == "__main__":
    unittest.main()
