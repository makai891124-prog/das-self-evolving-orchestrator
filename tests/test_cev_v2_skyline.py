"""Dedicated unit & adversarial tests for Phase 10 CEV v2 Dual-Envelope Skyline Capturer."""

from __future__ import annotations

import json
import unittest
from pathlib import Path

from orchestrator.cev_v2_skyline_engine import (
    CEVv2Config,
    DEFAULT_CEV_V2_CONFIG,
    _cosine,
    capture_and_rank_cev_v2,
    compute_peak_field_state,
    run_cev_v2_ablation,
    score_problem_cev_v2,
)
from orchestrator.gap_contour_transfer_engine import verify_ledger_integrity

ORCH_ROOT = Path(__file__).resolve().parents[1]


class TestCEVv2SkylineEngine(unittest.TestCase):
    def test_config_rejects_nan_inf_negative_and_nonzero_points(self) -> None:
        nan = float("nan")
        inf = float("inf")
        for bad in (
            dict(points_weight=0.01),
            dict(points_weight=nan),
            dict(skyline_weight=0.50),
            dict(skyline_weight=nan),
            dict(skyline_weight=-1.0, connection_weight=1.54),
            dict(wall_kernel_weight=-0.1),
            dict(wall_kernel_weight=nan),
            dict(wall_kernel_sigma=0.0),
            dict(wall_kernel_sigma=nan),
            dict(saturation_kernel_sigma=inf),
        ):
            with self.assertRaises(ValueError):
                CEVv2Config(**bad)

    def test_cosine_and_malformed_ledger_cards_never_corrupt_scores(self) -> None:
        self.assertEqual(_cosine([float("nan"), 1.0], [1.0, 0.0]), 0.0)
        self.assertEqual(_cosine([0.0, 0.0], [1.0, 0.0]), 0.0)
        bad_ledger = [
            {"problem_id": "nan_pk", "outcome": "PROVED", "signature_vector": [float("nan")] * 7},
            {"problem_id": "zero_wall", "outcome": "OBSTRUCTED_GAP", "obstruction_class": "LOGIC_ZFC_WALL", "signature_vector": [0.0] * 7},
            {"problem_id": "str_vec", "outcome": "PROVED", "signature_vector": ["a"] * 7},
            {"problem_id": "missing_gap_vec", "outcome": "PARTIAL_CONTOUR", "obstruction_class": "MODEL_TACTIC_GAP"},
            {"problem_id": "bad_gap_mag", "outcome": "PARTIAL_CONTOUR", "gap_magnitude": "bad", "signature_vector": [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]},
        ]
        state = compute_peak_field_state(bad_ledger)
        self.assertEqual(state["proved_peak_count"], 0)
        self.assertEqual(state["wall_barrier_count"], 0)
        self.assertEqual(state["skipped_invalid_cards"], 4)
        self.assertTrue(state["barycenter_confined"])
        res = score_problem_cev_v2({"problem_id": "c1", "title": "Gauge cohomology holonomy"}, ledger_cards=bad_ledger, field_state=state)
        self.assertGreater(res["cev_v2_score"], 0.0)
        with self.assertRaises(ValueError):
            score_problem_cev_v2({"problem_id": "bad_c", "closure_modules": "abc"}, ledger_cards=[])
        with self.assertRaises(ValueError):
            score_problem_cev_v2({"problem_id": "neg_c", "closure_modules": -5}, ledger_cards=[])

    def test_alias_self_transfer_and_wall_transfer_excluded(self) -> None:
        ledger = [
            {
                "problem_id": "PHYS-P9-01",
                "domain": "physics",
                "desk": "physlib",
                "outcome": "PROVED",
                "active_axes": ["D1_SymmetryGroup", "D6_OperatorHarmonic"],
                "signature_vector": [0.5, 0.0, 0.0, 0.0, 0.0, 0.86, 0.0],
            },
            {
                "problem_id": "wall-card-01",
                "domain": "math",
                "desk": "goldbach",
                "outcome": "OBSTRUCTED_GAP",
                "obstruction_class": "LOGIC_ZFC_WALL",
                "signature_vector": [0.0, 0.0, 0.9, 0.0, 0.43, 0.0, 0.0],
            },
        ]
        cand = {
            "problem_id": "physlib-issue-1893-poisson-bracket-jacobi",
            "domain": "physics",
            "desk": "physlib",
            "title": "Poisson Bracket Jacobi",
            "tags": ["poisson_bracket", "jacobi", "symplectic"],
        }
        scored = score_problem_cev_v2(cand, ledger_cards=ledger)
        tr_ids = [t.get("target_problem_id") or t.get("problem_id") for t in scored["cross_domain_transfers"]]
        self.assertNotIn("PHYS-P9-01", tr_ids)
        self.assertNotIn("wall-card-01", tr_ids)

    def test_zero_points_perturbation_invariance_nine_orders(self) -> None:
        ledger = [
            {
                "problem_id": "pk1",
                "domain": "math",
                "outcome": "PROVED",
                "active_axes": ["D1_SymmetryGroup", "D2_CohomologyObstruction"],
                "signature_vector": [0.7, 0.7, 0.0, 0.0, 0.0, 0.0, 0.0],
            },
            {
                "problem_id": "w1",
                "domain": "math",
                "outcome": "OBSTRUCTED_GAP",
                "obstruction_class": "LOGIC_ZFC_WALL",
                "signature_vector": [0.0, 0.0, 0.9, 0.0, 0.4, 0.0, 0.0],
            },
        ]
        cands_a = [
            {"problem_id": "c1", "domain": "physics", "desk": "physlib", "title": "Gauge cohomology holonomy", "points": 1},
            {"problem_id": "c2", "domain": "math", "desk": "goldbach", "title": "Prime sieve obstruction", "points": 10**9},
        ]
        cands_b = [
            {**cands_a[0], "points": 10**9, "score_hint": -10**18},
            {**cands_a[1], "points": float("nan"), "score_hint": float("inf")},
        ]
        ra = capture_and_rank_cev_v2(cands_a, ledger_cards=ledger, config=DEFAULT_CEV_V2_CONFIG)
        rb = capture_and_rank_cev_v2(cands_b, ledger_cards=ledger, config=DEFAULT_CEV_V2_CONFIG)
        self.assertEqual(ra["receipt_sha256"], rb["receipt_sha256"])
        self.assertEqual(ra["ranked_queue"], rb["ranked_queue"])

    def test_ablation_apples_to_apples_and_hash_chain(self) -> None:
        ablation = run_cev_v2_ablation(ORCH_ROOT)
        self.assertEqual(ablation["points_perturbation_max_delta"], 0.0)
        self.assertTrue(ablation["points_perturbation_rank_exact"])
        self.assertTrue(ablation["field_state_summary"]["barycenter_confined"])
        wp = ablation["synthetic_probes"]["wall_neighbor_probe_rank"]
        pp = ablation["synthetic_probes"]["proved_peak_neighbor_probe_rank"]
        self.assertLess(wp["score_full"], wp["score_no_smooth_wall"])
        self.assertGreaterEqual(wp["cev_v2_full"], wp["cev_v2_no_smooth_wall"])
        self.assertLess(pp["score_full"], pp["score_no_smooth_sat"])
        self.assertGreater(pp["cev_v2_full"], pp["cev_v2_no_smooth_sat"])
        # Apples-to-apples check: CEV v1 full-field top-5 has strictly lower wall distance than v2
        v1_wd = ablation["top5_comparison"]["cev_v1"]["mean_dist_to_nearest_wall_7d"]
        v2_wd = ablation["top5_comparison"]["cev_v2_full"]["mean_dist_to_nearest_wall_7d"]
        self.assertLess(v1_wd, 0.45)
        self.assertGreater(v2_wd, v1_wd)
        _ = json.dumps(ablation)
        integrity = verify_ledger_integrity(ORCH_ROOT / "datasets" / "problem_contour_ledger_v1.jsonl")
        self.assertTrue(integrity["valid"], integrity.get("error"))


if __name__ == "__main__":
    unittest.main()
