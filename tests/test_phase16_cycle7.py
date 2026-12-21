"""Unit & receipt-integrity tests for Phase 16 / Cycle 7."""

from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from orchestrator.lazy_noflush_cone_scheduler import (
    lazy_noflush_cone_skyline_pack,
    run_phase16_multiseed_benchmark,
)
from orchestrator.streaming_wavefront_executor import simulate_streaming_wavefront_liveness

ROOT = Path(__file__).resolve().parent.parent


def _verify_receipt(path: Path) -> dict:
    d = json.loads(path.read_text(encoding="utf-8"))
    rec = d.pop("receipt_sha256")
    got = hashlib.sha256(json.dumps(d, sort_keys=True).encode("utf-8")).hexdigest()
    assert rec == got, f"{path.name}: expected {rec}, got {got}"
    d["receipt_sha256"] = rec
    return d


class TestPhase16Cycle7(unittest.TestCase):
    def test_empty_oversized_whitespace_and_guards(self) -> None:
        empty = lazy_noflush_cone_skyline_pack({}, {}, 12000)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["cross_chunk_node_edges"], 0)
        deps = {"a": [], "b": ["a"], "c": ["b"]}
        sizes = {"a": 50000, "b": 1000, "c": 1000}
        pk = lazy_noflush_cone_skyline_pack(deps, sizes, 12000)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), 3)
        self.assertGreaterEqual(sim["peak_resident_bytes"], 50000)
        with self.assertRaises(ValueError):
            lazy_noflush_cone_skyline_pack({" ": []}, {" ": 10}, 100)
        with self.assertRaises(ValueError):
            lazy_noflush_cone_skyline_pack({"a": []}, {"a": 10}, True)  # type: ignore[arg-type]

    def test_deep_chain_n2500_iterative_safety(self) -> None:
        n = 2500
        deps = {f"n{i}": ([] if i == 0 else [f"n{i - 1}"]) for i in range(n)}
        sizes = {f"n{i}": 100 for i in range(n)}
        pk = lazy_noflush_cone_skyline_pack(deps, sizes, 10000)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), n)
        self.assertGreaterEqual(pk["minimal_hasse_chunk_edges"], 1)

    def test_archived_phase16_benchmark_receipt_and_24_configs(self) -> None:
        d = _verify_receipt(ROOT / "results" / "phase16_lazy_noflush_multiseed_benchmark.json")
        self.assertEqual(d["points_weight"], 0.0)
        self.assertEqual(d["config_count"], 24)
        self.assertEqual(d["shuffled_config_count"], 20)
        self.assertEqual(len(d["configs"]), 24)
        self.assertEqual(d["summary_counts"]["chunks_le_lazy_of_24"], 24)
        # Re-run live to confirm exact determinism!
        live = run_phase16_multiseed_benchmark(12000)
        self.assertEqual(live["receipt_sha256"], d["receipt_sha256"])

    def test_mathpy_q16to25_and_29repo_drift_receipts(self) -> None:
        m = _verify_receipt(ROOT / "results" / "phase16_mathpy_q16to25_scope_audit.json")
        self.assertEqual(m["points_weight"], 0.0)
        self.assertEqual(m["yaml_pdf_count"], 199)
        self.assertEqual(m["contents_pdf_count"], 748)
        self.assertEqual(m["total_unique_pdf_refs_in_q16to25"], 15)
        self.assertEqual(sum(m["matrix_totals"].values()), 15)
        self.assertEqual(len(m["families"]), 10)
        for fam in m["families"]:
            self.assertEqual(fam["points_weight"], 0.0)
            self.assertEqual(fam["formalized_in"], [])
            for ex in fam["scope_excerpts"]:
                self.assertLessEqual(len(ex), 240)
        dr = _verify_receipt(ROOT / "results" / "phase16_29repo_drift_check.json")
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["checked_count"], 29)
        self.assertEqual(len(dr["repos"]), 29)

    def test_protected_contour_ledger_untouched(self) -> None:
        ledger = ROOT / "datasets" / "problem_contour_ledger_v1.jsonl"
        lines = [ln for ln in ledger.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(lines), 43)
        last = json.loads(lines[-1])
        self.assertEqual(
            last["entry_hash"],
            "99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
