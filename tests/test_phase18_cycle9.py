"""Unit & receipt-integrity tests for Phase 18 / Cycle 9."""

from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from orchestrator.lazy_root_cone_scheduler import lazy_root_cone_skyline_pack
from orchestrator.lifetime_pinning_cone_scheduler import (
    lifetime_pinning_cone_skyline_pack,
    run_phase18_lifetime_pinning_sweep,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)

ROOT = Path(__file__).resolve().parent.parent


def _verify_receipt(path: Path) -> dict:
    d = json.loads(path.read_text(encoding="utf-8"))
    rec = d.pop("receipt_sha256")
    got = hashlib.sha256(json.dumps(d, sort_keys=True).encode("utf-8")).hexdigest()
    if rec != got:
        raise AssertionError(f"{path.name}: expected {rec}, got {got}")
    d["receipt_sha256"] = rec
    return d


class TestPhase18Cycle9(unittest.TestCase):
    def test_guards_empty_and_oversized(self) -> None:
        empty = lifetime_pinning_cone_skyline_pack({}, {}, 12000, 1, 4, pin_max_gap=5)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["gap_flushes"], 0)
        self.assertEqual(empty["theta_flushes"], 0)
        deps = {"a": [], "b": ["a"], "c": ["b"]}
        sizes = {"a": 50000, "b": 1000, "c": 1000}
        pk = lifetime_pinning_cone_skyline_pack(deps, sizes, 12000, 1, 4, pin_max_gap=2)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), 3)
        self.assertGreaterEqual(sim["peak_resident_bytes"], 50000)
        for kwargs in (
            {"flush_num": -1, "flush_den": 4},
            {"flush_num": 5, "flush_den": 4},
            {"flush_num": 1, "flush_den": 0},
            {"flush_num": True, "flush_den": 4},
            {"flush_num": 1, "flush_den": 4, "pin_max_gap": -1},
            {"flush_num": 1, "flush_den": 4, "pin_max_gap": True},
            {"flush_num": 1, "flush_den": 4, "cone_first": 0},
            {"flush_num": 1, "flush_den": 4, "tie_seed": "x" * 257},
        ):
            with self.assertRaises(ValueError):
                lifetime_pinning_cone_skyline_pack({"a": []}, {"a": 10}, 100, **kwargs)  # type: ignore[arg-type]

    def test_theta_0_equals_lazy_and_gap_flushes_reduce_coupling(self) -> None:
        deps, sizes = build_100node_multicone_dag()
        pk_lazy = lazy_root_cone_skyline_pack(deps, sizes, 12000)
        pk_t0 = lifetime_pinning_cone_skyline_pack(deps, sizes, 12000, 0, 1, pin_max_gap=None)
        self.assertEqual(pk_t0["chunks"], pk_lazy["chunks"])
        # Zero-byte regression (Cycle 9 R1 Agent #3 M1): theta=0/1 MUST flush on zero-byte chunks like lazy.
        z_d = {"x3": [], "x4": [], "x0": ["x4"], "x1": ["x4", "x0", "x3"], "x5": ["x1"], "x2": ["x1", "x3"]}
        z_s = {"x3": 1, "x4": 0, "x0": 0, "x1": 100, "x5": 0, "x2": 1}
        self.assertEqual(
            lifetime_pinning_cone_skyline_pack(z_d, z_s, 1, 0, 1, pin_max_gap=None)["chunks"],
            lazy_root_cone_skyline_pack(z_d, z_s, 1)["chunks"],
        )
        z2_d = {"r1": [], "c00_a_00": ["r1"], "c01_b_00": ["r1"]}
        z2_s = {"r1": 12001, "c00_a_00": 0, "c01_b_00": 0}
        for gap in (None, 0, 5):
            self.assertEqual(
                lifetime_pinning_cone_skyline_pack(z2_d, z2_s, 12000, 0, 1, pin_max_gap=gap)["chunks"],
                lazy_root_cone_skyline_pack(z2_d, z2_s, 12000)["chunks"],
            )
        pk_gap0 = lifetime_pinning_cone_skyline_pack(deps, sizes, 12000, 1, 1, pin_max_gap=0)
        pk_nogap = lifetime_pinning_cone_skyline_pack(deps, sizes, 12000, 1, 1, pin_max_gap=None)
        self.assertGreaterEqual(len(pk_gap0["chunks"]), len(pk_nogap["chunks"]))

    def test_deep_chain_and_chord_n2500_iterative_safety(self) -> None:
        n = 2500
        deps = {f"n{i}": ([] if i == 0 else ([f"n{i - 1}"] if i < 25 else [f"n{i - 1}", f"n{i - 25}"])) for i in range(n)}
        sizes = {f"n{i}": 100 for i in range(n)}
        pk = lifetime_pinning_cone_skyline_pack(deps, sizes, 10000, 3, 20, pin_max_gap=5)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), n)
        self.assertGreaterEqual(pk["minimal_hasse_chunk_edges"], 1)

    def test_phase18_sweep_receipt_and_determinism(self) -> None:
        d = _verify_receipt(ROOT / "results" / "phase18_lifetime_pinning_sweep.json")
        self.assertEqual(d["points_weight"], 0.0)
        self.assertEqual(d["config_count"], 44)
        self.assertEqual(d["shuffled_config_count"], 40)
        self.assertTrue(d["theta_0_1_equals_lazy_all_44"])
        self.assertEqual(d["vs_lazy_shuffled_40"]["theta_3_20"]["chunks_le_lazy_of_40"], 40)
        self.assertEqual(d["vs_lazy_shuffled_40"]["pin_1_4_gap5"]["chunks_le_lazy_of_40"], 40)
        self.assertEqual(d["vs_lazy_shuffled_40"]["pin_1_4_gap5"]["strictly_beats_lazy_peak_and_chunks_of_40"], 12)
        live = run_phase18_lifetime_pinning_sweep(12000)
        self.assertEqual(live["receipt_sha256"], d["receipt_sha256"])

    def test_mathpy_q31to40_drift_and_protected_ledger(self) -> None:
        m = _verify_receipt(ROOT / "results" / "phase18_mathpy_q31to40_scope_audit.json")
        self.assertEqual(m["points_weight"], 0.0)
        self.assertEqual(m["yaml_pdf_count"], 199)
        self.assertEqual(m["contents_preprints_pdf_count"], 748)
        self.assertEqual(m["contents_all_md_pdf_links"], 749)
        self.assertEqual(m["overview_pdf_diff"], ["overview.pdf"])
        self.assertEqual(m["family_count"], 10)
        self.assertEqual(m["unique_pdf_count"], 12)
        self.assertEqual(sum(m["matrix_counts"].values()), 12)
        for fam in m["families"]:
            self.assertEqual(fam["points_weight"], 0.0)
            self.assertEqual(fam["formalized_in"], [])
            for p in fam["pdfs"]:
                self.assertTrue(p["path"].startswith("preprints/"))
            for ex in fam["scope_excerpts"]:
                self.assertLessEqual(len(ex), 240)

        dr = _verify_receipt(ROOT / "results" / "phase18_29repo_drift_check.json")
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["checked_count"], 29)
        self.assertEqual(len(dr["repos"]), 29)

        ledger = ROOT / "datasets" / "problem_contour_ledger_v1.jsonl"
        lines = [ln for ln in ledger.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(lines), 43)
        self.assertEqual(
            json.loads(lines[-1])["entry_hash"],
            "99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
