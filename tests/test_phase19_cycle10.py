"""Unit, adversarial, -O-safety, disjoint-split & receipt tests for Phase 19 (Cycle 10)."""

from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from orchestrator.adaptive_scale_cone_scheduler import (
    HELDOUT_SEEDS,
    RULE_TABLES,
    TRAIN_SEEDS,
    adaptive_scale_cone_skyline_pack,
    extract_dag_scale_features,
    run_phase19_adaptive_scale_heldout_sweep,
    select_scale_params,
)
from orchestrator.streaming_wavefront_executor import build_100node_multicone_dag

ROOT = Path(__file__).resolve().parent.parent


def _verify_receipt(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    rec = data["receipt_sha256"]
    if type(rec) is not str or len(rec) != 64 or not all(c in "0123456789abcdef" for c in rec):
        raise AssertionError(f"bad receipt format in {path}")
    payload = {k: v for k, v in data.items() if k != "receipt_sha256"}
    got = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    if got != rec:
        raise AssertionError(f"receipt mismatch in {path}: {got} != {rec}")
    return data


class TestPhase19Cycle10(unittest.TestCase):
    def test_seed_splits_disjoint_and_rule_monotonicity(self) -> None:
        self.assertEqual(len(TRAIN_SEEDS), 10)
        self.assertEqual(len(HELDOUT_SEEDS), 10)
        self.assertTrue(set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS))
        # sel_mono_theta: weakly decreasing theta = fn / fd
        prev = None
        for n in (0, 100, 150, 151, 200, 350, 351, 500, 750, 751, 1000, 5000):
            fn, fd, gap = select_scale_params("sel_mono_theta", n)
            self.assertIsNone(gap)
            if prev is not None:
                pfn, pfd = prev
                self.assertLessEqual(fn * pfd, pfn * fd)
            prev = (fn, fd)
        # sel_mono_joint: weakly decreasing theta AND gap (None = +inf)
        prev_j = None
        for n in (0, 100, 150, 151, 200, 350, 351, 500, 1000):
            fn, fd, gap = select_scale_params("sel_mono_joint", n)
            if prev_j is not None:
                pfn, pfd, pgap = prev_j
                self.assertLessEqual(fn * pfd, pfn * fd)
                if pgap is None:
                    pass
                else:
                    self.assertIsNotNone(gap)
                    self.assertLessEqual(gap, pgap)
            prev_j = (fn, fd, gap)
        # sel_fitted_4tier exact tier check
        self.assertEqual(select_scale_params("sel_fitted_4tier", 100), (1, 1, None))
        self.assertEqual(select_scale_params("sel_fitted_4tier", 200), (1, 1, 2))
        self.assertEqual(select_scale_params("sel_fitted_4tier", 500), (1, 4, 0))
        self.assertEqual(select_scale_params("sel_fitted_4tier", 1000), (3, 20, None))

    def test_guards_and_zero_bare_asserts(self) -> None:
        import ast
        src = (ROOT / "orchestrator" / "adaptive_scale_cone_scheduler.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])
        deps, sizes = build_100node_multicone_dag()
        feats = extract_dag_scale_features(deps, sizes, 12000)
        self.assertEqual(feats["node_count"], 100)
        self.assertEqual(feats["total_bytes"], sum(sizes.values()))
        self.assertEqual(feats["bytes_per_cap_floor"], sum(sizes.values()) // 12000)
        plan = adaptive_scale_cone_skyline_pack(deps, sizes, 12000, "sel_fitted_4tier")
        self.assertEqual(plan["selected_params"], {"flush_num": 1, "flush_den": 1, "pin_max_gap": None})
        for fn, args in (
            (select_scale_params, ("unknown_rule", 100)),
            (select_scale_params, (123, 100)),
            (select_scale_params, ("sel_mono_theta", True)),
            (select_scale_params, ("sel_mono_theta", -1)),
            (select_scale_params, ("sel_mono_theta", float("nan"))),
            (extract_dag_scale_features, (deps, sizes, 0)),
            (extract_dag_scale_features, (deps, sizes, True)),
            (extract_dag_scale_features, (deps, sizes, float("inf"))),
            (run_phase19_adaptive_scale_heldout_sweep, (0,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_phase19_receipts_and_honest_heldout_gate(self) -> None:
        sw = _verify_receipt(ROOT / "results" / "phase19_adaptive_scale_heldout_sweep.json")
        self.assertEqual(sw["points_weight"], 0.0)
        self.assertTrue(sw["train_seeds_disjoint_from_heldout"])
        self.assertEqual(sw["train_summary"]["shuffled_config_count"], 40)
        self.assertEqual(sw["heldout_evaluation"]["shuffled_config_count"], 40)
        self.assertEqual(sw["train_summary"]["config_count"], 44)
        self.assertEqual(sw["heldout_evaluation"]["config_count"], 44)
        self.assertEqual(len(sw["heldout_evaluation"]["configs"]), 44)
        for rname in RULE_TABLES:
            self.assertTrue(sw["train_summary"]["selector_gate"][rname]["passes_joint_success_criterion"])
            self.assertFalse(sw["heldout_evaluation"]["selector_gate"][rname]["passes_joint_success_criterion"])

        q41 = _verify_receipt(ROOT / "results" / "phase19_mathpy_q41to50_scope_audit.json")
        self.assertEqual(q41["points_weight"], 0.0)
        self.assertEqual(q41["family_count"], 10)
        self.assertEqual(q41["unique_pdf_count"], 12)
        self.assertEqual(q41["matrix_counts"], {"YC": 5, "-C": 7, "Y-": 0, "--": 0})
        self.assertTrue(all(f["formalized_in"] == [] for f in q41["families"]))
        self.assertTrue(all(f["points_weight"] == 0.0 for f in q41["families"]))

        dr = _verify_receipt(ROOT / "results" / "phase19_29repo_drift_check.json")
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["checked_count"], 29)
        self.assertIn("snapshot_utc", dr)
        self.assertIn("snapshot_note", dr)

    def test_phase19_empty_dag_boundary(self) -> None:
        feats = extract_dag_scale_features({}, {}, 12000)
        self.assertEqual(feats["node_count"], 0)
        plan = adaptive_scale_cone_skyline_pack({}, {}, 12000, "sel_mono_theta")
        self.assertEqual(plan["chunks"], [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
