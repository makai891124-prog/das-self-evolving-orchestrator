"""Phase 14 / Cycle 5 tests: lazy-root cone streaming, 29/29 repo harvest & top-5 mathpy scope audit."""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from orchestrator.lazy_root_cone_scheduler import (
    build_500node_12cone_dag,
    lazy_root_cone_skyline_pack,
)
from orchestrator.streaming_wavefront_executor import simulate_streaming_wavefront_liveness


class TestPhase14LazyRootConeStreaming(unittest.TestCase):
    def test_500node_12cone_dag_shape_and_liveness(self) -> None:
        deps, sizes = build_500node_12cone_dag()
        self.assertEqual(len(deps), 500)
        self.assertEqual(len(sizes), 500)
        pack = lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=12000)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pack)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])
        self.assertEqual(sum(len(ch) for ch in pack["chunks"]), 500)

    def test_benchmark_json_9configs_receipt_and_honest_tradeoffs(self) -> None:
        p = ROOT / "results" / "phase14_lazy_root_cone_benchmark.json"
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], "phase14_lazy_root_cone_benchmark.v1")
        self.assertEqual(data["total_configs"], 9)
        self.assertEqual(len(data["configs"]), 9)
        claimed = data.pop("receipt_sha256")
        rehash = hashlib.sha256(json.dumps(data, sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(claimed, rehash)
        for cfg in data["configs"]:
            for m in ("wavefront_skyline", "naive_lex_topo", "cone_aware_skyline", "lazy_root_cone_skyline"):
                self.assertTrue(cfg[m]["packing_order_valid"])
                self.assertTrue(cfg[m]["zero_residual_leak"])

    def test_deep_chain_with_top_chord_no_recursion_error(self) -> None:
        for n in (1500, 2500):
            deps = {f"n{i:04d}": ([] if i == 0 else ([f"n{i - 1:04d}", "n0000"] if i == n - 1 else [f"n{i - 1:04d}"])) for i in range(n)}
            sizes = {f"n{i:04d}": 100 for i in range(n)}
            pack = lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=1000)
            self.assertEqual(sum(len(c) for c in pack["chunks"]), n)
            self.assertGreaterEqual(pack["minimal_hasse_chunk_edges"], 1)

    def test_strict_input_guards(self) -> None:
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"a": []}, {"a": 1}, max_chunk_bytes=0)
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"a": []}, {"a": 1}, max_chunk_bytes=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack([], {"a": 1})  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"": []}, {"": 1})
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"a": "b"}, {"a": 1, "b": 1})  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"a": ["ghost"]}, {"a": 1})
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"a": ["b"], "b": ["a"]}, {"a": 1, "b": 1})
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"a": []}, {"a": True})  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            lazy_root_cone_skyline_pack({"   ": []}, {"   ": 1})
        # Oversized singleton and oversized root must emit singleton chunks instead of crashing
        single = lazy_root_cone_skyline_pack({"big": []}, {"big": 200}, max_chunk_bytes=100)
        sim_s = simulate_streaming_wavefront_liveness({"big": []}, {"big": 200}, single)
        self.assertEqual(single["chunks"], [["big"]])
        self.assertTrue(sim_s["packing_order_valid"])
        self.assertTrue(sim_s["zero_residual_leak"])
        ovr_root = lazy_root_cone_skyline_pack({"a": [], "b": ["a"]}, {"a": 500, "b": 10}, max_chunk_bytes=100)
        sim_r = simulate_streaming_wavefront_liveness({"a": [], "b": ["a"]}, {"a": 500, "b": 10}, ovr_root)
        self.assertTrue(sim_r["packing_order_valid"])
        self.assertTrue(sim_r["zero_residual_leak"])


class TestPhase14HarvestAndMathpyTop5(unittest.TestCase):
    def test_complete_29repo_harvest_receipt_and_zero_points(self) -> None:
        p = ROOT / "results" / "phase14_complete_29repo_harvest.json"
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], "phase14_complete_29repo_harvest.v1")
        self.assertEqual(data["repo_count"], 29)
        self.assertEqual(len(data["repos"]), 29)
        self.assertEqual(data["coverage_pct"], 100.0)
        self.assertEqual(data["points_weight"], 0.0)
        self.assertEqual(data["failed_key_paths"], [])
        self.assertEqual(len({r["repo"] for r in data["repos"]}), 29)
        claimed = data.pop("receipt_sha256")
        rehash = hashlib.sha256(json.dumps(data, sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(claimed, rehash)
        total_200 = sum(
            1 for r in data["repos"] for st in r["key_path_http_status"].values() if st == 200
        )
        self.assertEqual(total_200, data["verified_key_paths_http_200"])

    def test_mathpy_top5_scope_audit_receipt_and_zero_points(self) -> None:
        p = ROOT / "results" / "phase14_mathpy_top5_scope_audit.json"
        data = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], "phase14_mathpy_top5_scope_audit.v1")
        self.assertEqual(data["points_weight"], 0.0)
        self.assertEqual(data["yaml_pdf_count"], 199)
        self.assertEqual(data["contents_pdf_count"], 748)
        self.assertEqual(len(data["families"]), 5)
        self.assertEqual(data["total_unique_pdf_refs_in_top5"], 27)
        self.assertEqual(data["matrix_totals"], {"YC": 11, "-C": 15, "Y-": 0, "--": 1})
        for f in data["families"]:
            self.assertEqual(f["points_weight"], 0.0)
            self.assertEqual(sum(f["matrix_counts"].values()), f["unique_pdf_count"])
        claimed = data.pop("receipt_sha256")
        rehash = hashlib.sha256(json.dumps(data, sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(claimed, rehash)

    def test_protected_ledger_untouched(self) -> None:
        p = ROOT / "datasets" / "problem_contour_ledger_v1.jsonl"
        lines = [ln for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(lines), 43)
        last = json.loads(lines[-1])
        self.assertEqual(
            last["entry_hash"],
            "99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
