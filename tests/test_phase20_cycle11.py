"""Unit, adversarial, -O-safety, 3-way disjoint-split & receipt tests for Phase 20 (Cycle 11)."""

from __future__ import annotations

import ast
import hashlib
import json
import unittest
from pathlib import Path

from orchestrator.power_sweep_dynamic_consumer_scheduler import (
    ALL_POLICIES,
    DYN_MODES,
    HELDOUT_SEEDS,
    POWER_SWEEP_SEEDS,
    TRAIN_SEEDS,
    _paired_bootstrap_ci95,
    _quantile_linear,
    dynamic_consumer_cone_skyline_pack,
    run_phase20_power_sweep,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)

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


class TestPhase20Cycle11(unittest.TestCase):
    def test_three_way_seed_splits_disjoint(self) -> None:
        self.assertEqual(len(TRAIN_SEEDS), 10)
        self.assertEqual(len(HELDOUT_SEEDS), 10)
        self.assertEqual(len(POWER_SWEEP_SEEDS), 50)
        self.assertTrue(set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS))
        self.assertTrue(set(TRAIN_SEEDS).isdisjoint(POWER_SWEEP_SEEDS))
        self.assertTrue(set(HELDOUT_SEEDS).isdisjoint(POWER_SWEEP_SEEDS))

    def test_ast_zero_assert_and_valueerror_guards(self) -> None:
        src = (ROOT / "orchestrator" / "power_sweep_dynamic_consumer_scheduler.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

        deps, sizes = build_100node_multicone_dag()
        for fn, args in (
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 0, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 10**9 + 1, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, True, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, float("nan"), "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "unknown_mode")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, 123)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 5, 4)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 1, 0)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 1, 4, 1)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 1, 4, True, 99)),
            (run_phase20_power_sweep, (0,)),
            (run_phase20_power_sweep, (12000, ("s1", "s1"))),
            (run_phase20_power_sweep, (12000, ())),
            (run_phase20_power_sweep, (12000, "ab")),
            (run_phase20_power_sweep, (12000, 123)),
            (run_phase20_power_sweep, (12000, ("x" * 257,))),
            (run_phase20_power_sweep, (12000, (" ",))),
            (run_phase20_power_sweep, (12000, ("s1",), 50)),
            (_paired_bootstrap_ci95, ([float("nan")], 10)),
            (_paired_bootstrap_ci95, ([1, 2], True)),
            (_paired_bootstrap_ci95, ([], 10)),
            (_quantile_linear, ([1, 2], 1, 0)),
            (_quantile_linear, ([1, 2], 3, 2)),
            (_quantile_linear, ([1, True], 1, 2)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        overlap = run_phase20_power_sweep(12000, seeds=("phase18_s01",), n_resamples=100)
        self.assertFalse(overlap["three_way_splits_disjoint"])

    def test_empty_dag_and_dynamic_consumer_sanity(self) -> None:
        for mode in DYN_MODES:
            empty_plan = dynamic_consumer_cone_skyline_pack({}, {}, 12000, mode=mode)
            self.assertEqual(empty_plan["chunks"], [])
            self.assertEqual(empty_plan["consumer_flushes"], 0)
            self.assertEqual(empty_plan["evict_saved_flushes"], 0)

        deps, sizes = build_100node_multicone_dag()
        all_nodes = set(deps) | set(sizes)
        for mode in DYN_MODES:
            plan = dynamic_consumer_cone_skyline_pack(deps, sizes, 12000, mode=mode)
            flat = [u for ch in plan["chunks"] for u in ch]
            self.assertEqual(len(flat), len(all_nodes))
            self.assertEqual(set(flat), all_nodes)
            sim = simulate_streaming_wavefront_liveness(deps, sizes, plan)
            self.assertGreater(sim["peak_resident_bytes"], 0)

    def test_phase20_receipts_and_honest_prereg_gate(self) -> None:
        sw = _verify_receipt(ROOT / "results" / "phase20_power_sweep_dynamic_consumer.json")
        self.assertEqual(sw["points_weight"], 0.0)
        self.assertTrue(sw["three_way_splits_disjoint"])
        self.assertEqual(sw["n_seeds"], 50)
        self.assertEqual(sw["n_shuffled_configs_per_policy"], 200)
        self.assertEqual(sw["policies"], list(ALL_POLICIES))
        for p in ALL_POLICIES:
            if p == "lazy":
                continue
            ov = sw["overall_vs_lazy"][p]
            self.assertEqual(ov["wins"] + ov["ties"] + ov["losses"], 200)
            b = ov["peak_diff_bootstrap"]
            self.assertEqual(b["resamples"], 10000)
            self.assertLessEqual(b["ci95_lower"], b["mean_diff"])
            self.assertLessEqual(b["mean_diff"], b["ci95_upper"])
            self.assertFalse(sw["prereg_gate"][p]["passes_prereg_gate"])

        q51 = _verify_receipt(ROOT / "results" / "phase20_mathpy_q51to60_scope_audit.json")
        self.assertEqual(q51["points_weight"], 0.0)
        self.assertEqual(q51["family_count"], 10)
        self.assertEqual(q51["contents_all_md_pdf_links"], 749)
        self.assertEqual(q51["contents_preprints_pdf_count"], 748)
        self.assertEqual(q51["yaml_pdf_count"], 199)
        self.assertEqual(sum(q51["matrix_counts"].values()), q51["unique_pdf_count"])
        self.assertTrue(all(f["formalized_in"] == [] for f in q51["families"]))
        self.assertTrue(all(f["points_weight"] == 0.0 for f in q51["families"]))
        # Ensure strict disjointness from mathpy #1-#50
        prev_ids = {"238", "140", "227", "376", "087"}
        for fn in (
            "phase15_mathpy_next10_scope_audit.json",
            "phase16_mathpy_q16to25_scope_audit.json",
            "phase17_mathpy_q26to30_scope_audit.json",
            "phase18_mathpy_q31to40_scope_audit.json",
            "phase19_mathpy_q41to50_scope_audit.json",
        ):
            prev_ids.update(f["family_id"] for f in json.loads((ROOT / "results" / fn).read_text(encoding="utf-8"))["families"])
        q51_ids = {f["family_id"] for f in q51["families"]}
        self.assertTrue(prev_ids.isdisjoint(q51_ids))

        dr = _verify_receipt(ROOT / "results" / "phase20_29repo_drift_check.json")
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["checked_count"], 29)
        self.assertIn("snapshot_utc", dr)
        self.assertIn("snapshot_note", dr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
