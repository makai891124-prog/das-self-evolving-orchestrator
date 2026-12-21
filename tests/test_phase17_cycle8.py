"""Unit & receipt-integrity tests for Phase 17 / Cycle 8."""

from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from orchestrator.adaptive_flush_cone_scheduler import (
    adaptive_flush_cone_skyline_pack,
    run_phase17_adaptive_flush_sweep,
)
from orchestrator.lazy_root_cone_scheduler import lazy_root_cone_skyline_pack
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)

ROOT = Path(__file__).resolve().parent.parent


def _verify_receipt(path: Path) -> dict:
    d = json.loads(path.read_text(encoding="utf-8"))
    rec = d.pop("receipt_sha256")
    got = hashlib.sha256(json.dumps(d, sort_keys=True).encode("utf-8")).hexdigest()
    assert rec == got, f"{path.name}: expected {rec}, got {got}"
    d["receipt_sha256"] = rec
    return d


class TestPhase17Cycle8(unittest.TestCase):
    def test_exact_rational_guards_empty_and_oversized(self) -> None:
        empty = adaptive_flush_cone_skyline_pack({}, {}, 12000, flush_num=1, flush_den=4)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["cross_chunk_node_edges"], 0)
        deps = {"a": [], "b": ["a"], "c": ["b"]}
        sizes = {"a": 50000, "b": 1000, "c": 1000}
        pk = adaptive_flush_cone_skyline_pack(deps, sizes, 12000, flush_num=1, flush_den=4)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), 3)
        self.assertGreaterEqual(sim["peak_resident_bytes"], 50000)

        for kwargs in (
            {"flush_num": -1, "flush_den": 4},
            {"flush_num": 5, "flush_den": 4},
            {"flush_num": 1, "flush_den": 0},
            {"flush_num": True, "flush_den": 4},
            {"flush_num": 1, "flush_den": 4, "cone_first": 1},
            {"flush_num": 1, "flush_den": 4, "tie_seed": 123},
        ):
            with self.assertRaises(ValueError):
                adaptive_flush_cone_skyline_pack({"a": []}, {"a": 10}, 100, **kwargs)  # type: ignore[arg-type]

    def test_theta_0_equals_lazy_and_theta_4_no_premature_flush(self) -> None:
        deps, sizes = build_100node_multicone_dag()
        pk_lazy = lazy_root_cone_skyline_pack(deps, sizes, 12000)
        pk_t0 = adaptive_flush_cone_skyline_pack(deps, sizes, 12000, flush_num=0, flush_den=4, cone_first=True)
        self.assertEqual(pk_t0["chunks"], pk_lazy["chunks"])
        pk_t4 = adaptive_flush_cone_skyline_pack(deps, sizes, 12000, flush_num=4, flush_den=4, cone_first=True)
        self.assertLessEqual(len(pk_t4["chunks"]), len(pk_t0["chunks"]))
        # Fixed-cone tie-break preserves determinism
        p_a = adaptive_flush_cone_skyline_pack(deps, sizes, 12000, 1, 4, True, tie_seed="phase17_s1")
        p_b = adaptive_flush_cone_skyline_pack(deps, sizes, 12000, 1, 4, True, tie_seed="phase17_s1")
        self.assertEqual(p_a["chunks"], p_b["chunks"])

    def test_deep_chain_and_chord_n2500_iterative_safety(self) -> None:
        n = 2500
        deps = {f"n{i}": ([] if i == 0 else ([f"n{i - 1}"] if i < 20 else [f"n{i - 1}", f"n{i - 20}"])) for i in range(n)}
        sizes = {f"n{i}": 100 for i in range(n)}
        pk = adaptive_flush_cone_skyline_pack(deps, sizes, 10000, flush_num=1, flush_den=4)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), n)
        self.assertGreaterEqual(pk["minimal_hasse_chunk_edges"], 1)

    def test_phase17_sweep_receipt_and_determinism(self) -> None:
        d = _verify_receipt(ROOT / "results" / "phase17_adaptive_flush_sweep.json")
        self.assertEqual(d["points_weight"], 0.0)
        self.assertEqual(d["config_count"], 44)
        self.assertTrue(d["theta_0_4_cf_equals_lazy_canonical"])
        self.assertEqual(d["threshold_vs_lazy_shuffled_20"]["theta_1_4_cf"]["chunks_le_lazy_of_20"], 20)
        self.assertEqual(d["threshold_vs_lazy_shuffled_20"]["theta_1_4_cf"]["peak_losses_of_20"], 12)
        live = run_phase17_adaptive_flush_sweep(12000)
        self.assertEqual(live["receipt_sha256"], d["receipt_sha256"])

    def test_mathpy_q26to30_drift_and_protected_ledger(self) -> None:
        m = _verify_receipt(ROOT / "results" / "phase17_mathpy_q26to30_scope_audit.json")
        self.assertEqual(m["points_weight"], 0.0)
        self.assertEqual(m["yaml_pdf_count"], 199)
        self.assertEqual(m["contents_pdf_count"], 749)  # 748 preprints/*.pdf + 1 overview.pdf
        self.assertEqual(m["unique_pdf_count"], 5)
        self.assertEqual(sum(m["matrix_counts"].values()), 5)
        self.assertEqual(len(m["families"]), 5)
        for fam in m["families"]:
            self.assertEqual(fam["points_weight"], 0.0)
            self.assertEqual(fam["formalized_in"], [])
            for ex in fam["scope_excerpts"]:
                self.assertLessEqual(len(ex), 240)

        dr = _verify_receipt(ROOT / "results" / "phase17_29repo_drift_check.json")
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
