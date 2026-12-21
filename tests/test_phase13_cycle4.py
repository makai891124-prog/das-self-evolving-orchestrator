"""Phase 13 / Cycle 4 unit, adversarial, determinism & receipt integrity tests."""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from orchestrator.cone_aware_streaming_scheduler import (
    build_200node_8cone_dag,
    cone_aware_skyline_pack,
    run_phase13_cone_aware_benchmark,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)


class TestPhase13ConeAwareScheduler(unittest.TestCase):
    def test_rejects_invalid_inputs(self) -> None:
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": []}, {"a": 10}, max_chunk_bytes=0)
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": []}, {"a": 10}, max_chunk_bytes=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": []}, {"a": -1}, max_chunk_bytes=100)
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": []}, {"a": True}, max_chunk_bytes=100)  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": ["b"], "b": ["a"]}, {"a": 10, "b": 10}, max_chunk_bytes=100)
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": ["ghost"]}, {"a": 10}, max_chunk_bytes=100)
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": [], "b": [], "c": "ab"}, {"a": 1, "b": 1, "c": 1}, max_chunk_bytes=10)  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": [], "b": {"a": 1}}, {"a": 1, "b": 1}, max_chunk_bytes=10)  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"": []}, {"": 1}, max_chunk_bytes=10)
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({1: []}, {1: 1}, max_chunk_bytes=10)  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            cone_aware_skyline_pack({"a": None}, {"a": 1}, max_chunk_bytes=10)  # type: ignore[dict-item]

    def test_deep_1500node_chain_with_top_chord_no_recursion_error(self) -> None:
        n = 1500
        deps = {f"n{i:04d}": ([] if i == 0 else [f"n{i-1:04d}"]) for i in range(n)}
        deps[f"n{n-1:04d}"].append("n0000")
        sizes = {f"n{i:04d}": 10 for i in range(n)}
        packed = cone_aware_skyline_pack(deps, sizes, max_chunk_bytes=10)
        self.assertEqual(len(packed["chunks"]), n)
        self.assertEqual(packed["minimal_hasse_chunk_edges"], n - 1)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, packed)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])
        self.assertEqual(sim["minimal_hasse_chunk_edges"], n - 1)

    def test_empty_and_oversized_single_node_and_generic_names(self) -> None:
        empty = cone_aware_skyline_pack({}, {}, max_chunk_bytes=100)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["cross_chunk_node_edges"], 0)
        big = cone_aware_skyline_pack({"x": [], "y": ["x"]}, {"x": 500, "y": 50}, max_chunk_bytes=100)
        self.assertEqual(big["chunks"], [["x"], ["y"]])
        self.assertEqual(big["cross_chunk_node_edges"], 1)
        # Arbitrary non-c0_ DAG names use dominant-parent fallback cleanly
        deps = {"alpha": [], "beta": [], "gamma": ["alpha"], "delta": ["alpha", "beta"], "eps": ["gamma", "delta"]}
        sizes = {k: 40 for k in deps}
        packed = cone_aware_skyline_pack(deps, sizes, max_chunk_bytes=90)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, packed)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])

    def test_100node_and_200node_determinism_and_archived_receipt(self) -> None:
        r1 = run_phase13_cone_aware_benchmark()
        r2 = run_phase13_cone_aware_benchmark()
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])

        d100 = r1["dag_100node_5cone"]
        self.assertTrue(d100["cone_aware_skyline"]["packing_order_valid"])
        self.assertTrue(d100["cone_aware_skyline"]["zero_residual_leak"])
        self.assertLess(d100["deltas"]["cone_aware_minus_wavefront_peak_bytes"], 0)
        self.assertLess(d100["deltas"]["cone_aware_minus_naive_peak_bytes"], 0)
        self.assertLess(d100["deltas"]["cone_aware_minus_wavefront_cross_edges"], 0)

        d200 = r1["dag_200node_8cone"]
        self.assertTrue(d200["cone_aware_skyline"]["packing_order_valid"])
        self.assertTrue(d200["cone_aware_skyline"]["zero_residual_leak"])
        self.assertLess(d200["deltas"]["cone_aware_minus_wavefront_peak_bytes"], 0)
        self.assertLess(d200["deltas"]["cone_aware_minus_wavefront_cross_edges"], 0)
        self.assertLess(d200["deltas"]["cone_aware_minus_naive_cross_edges"], 0)

        # Verify archived JSON receipt matches live run
        archived = json.loads((ROOT / "results" / "phase13_cone_aware_streaming_benchmark.json").read_text(encoding="utf-8"))
        self.assertEqual(archived["receipt_sha256"], r1["receipt_sha256"])

        # Sanity: confirm DAG builders deterministic and exact sizes
        deps100, sizes100 = build_100node_multicone_dag()
        deps200, sizes200 = build_200node_8cone_dag()
        self.assertEqual(len(deps100), 100)
        self.assertEqual(len(deps200), 200)
        self.assertEqual(sum(sizes100.values()), 160935)
        self.assertEqual(sum(sizes200.values()), 337324)


class TestPhase13TriageAndHarvestReceipts(unittest.TestCase):
    @staticmethod
    def _verify_sha256_receipt(path: Path) -> dict:
        data = json.loads(path.read_text(encoding="utf-8"))
        receipt = data["receipt_sha256"]
        core = {k: v for k, v in data.items() if k != "receipt_sha256"}
        rehash = hashlib.sha256(json.dumps(core, sort_keys=True).encode("utf-8")).hexdigest()
        assert rehash == receipt, f"Receipt mismatch in {path.name}: {rehash} != {receipt}"
        return data

    def test_mathpy_complete_triage_receipt_and_zero_points_weight(self) -> None:
        data = self._verify_sha256_receipt(ROOT / "results" / "phase13_mathpy_complete_triage.json")
        self.assertEqual(data["points_weight"], 0.0)
        sa = data["set_algebra"]
        self.assertEqual(sa["yaml_unique_pdfs"], 199)
        self.assertEqual(sa["contents_unique_pdfs"], 748)
        self.assertEqual(sa["yaml_intersect_contents"], 197)
        self.assertEqual(sa["yaml_union_contents"], 750)
        self.assertEqual(len(sa["yaml_minus_contents"]), 2)
        self.assertEqual(sa["contents_minus_yaml_count"], 551)
        self.assertEqual(sa["lean_docs_md_files"], 252)
        self.assertEqual(sa["lean_docs_unique_pdfs"], 373)
        self.assertEqual(sa["all_3way_union_pdfs"], 751)
        self.assertEqual(sa["all_3way_union_pdfs"], sa["both_yaml_and_lean_docs"] + sa["yaml_only_not_in_lean_docs"] + sa["lean_docs_only_not_in_yaml"] + sa["contents_only_neither_yaml_nor_docs"])
        self.assertEqual(data["triage_queue_total"], 252)
        self.assertEqual(sum(data["bucket_counts"].values()), 252)
        for row in data["triage_queue_top30"]:
            self.assertEqual(row["points_weight"], 0.0)

    def test_20repo_harvest_receipt_and_all_http_200(self) -> None:
        data = self._verify_sha256_receipt(ROOT / "results" / "phase13_cycle4_expanded_repo_harvest.json")
        self.assertEqual(data["points_weight"], 0.0)
        self.assertEqual(data["repo_count"], 20)
        self.assertEqual(data["new_in_cycle4_count"], 9)
        self.assertEqual(data["failed_key_paths"], [])
        self.assertEqual(len(data["repos"]), 20)
        names = [r["repo"] for r in data["repos"]]
        self.assertEqual(len(names), len(set(names)))
        for r in data["repos"]:
            self.assertEqual(len(r["head_sha"]), 40)
            for kp, code in r["key_path_http_status"].items():
                self.assertEqual(code, 200, f"Non-200 on {r['repo']}:{kp} -> {code}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
