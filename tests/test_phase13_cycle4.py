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
        self.assertEqual(r1, r2)
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))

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

        # Verify complete archived benchmark payload AND SHA-256 receipt match live run
        archived = TestPhase13TriageAndHarvestReceipts._verify_sha256_receipt(
            ROOT / "results" / "phase13_cone_aware_streaming_benchmark.json"
        )
        self.assertEqual(archived, r1)
        self.assertEqual(json.dumps(archived, sort_keys=True), json.dumps(r1, sort_keys=True))

        # Sanity: confirm DAG builders deterministic and exact sizes
        deps100, sizes100 = build_100node_multicone_dag()
        deps200, sizes200 = build_200node_8cone_dag()
        self.assertEqual(len(deps100), 100)
        self.assertEqual(len(deps200), 200)
        self.assertEqual(sum(sizes100.values()), 160935)
        self.assertEqual(sum(sizes200.values()), 337324)

    def test_w4_audit_regressions_crown_hasse_parity_and_adversarial_inputs(self) -> None:
        import numpy as np

        from orchestrator.wavefront_skyline_scheduler import compute_hasse_redundant_edges

        # Crown-chain DAG (p=80 leaves sharing L=300 chain into 1 apex): exercises cached Hasse reduction
        p, L = 80, 300
        deps = {f"ch_{i:03d}": ([] if i == 0 else [f"ch_{i-1:03d}"]) for i in range(L)}
        for j in range(p):
            deps[f"lf_{j:03d}"] = ["ch_299"]
        deps["apex"] = [f"ch_{L-1:03d}"] + [f"lf_{j:03d}" for j in range(p)]
        sizes = {k: 10 for k in deps}
        packed = cone_aware_skyline_pack(deps, sizes, max_chunk_bytes=10)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, packed)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])
        self.assertEqual(packed["cross_chunk_node_edges"], sim["cross_chunk_node_edges"])
        self.assertEqual(packed["minimal_hasse_chunk_edges"], sim["minimal_hasse_chunk_edges"])
        # Direct edge apex -> ch_299 is transitively redundant through all 80 leaves
        self.assertEqual(packed["minimal_hasse_chunk_edges"], (L - 1) + p + p)

        # Empty & oversized DAG parity with origin/main streaming executor (saving_pct == 0.0 on empty/zero)
        empty = cone_aware_skyline_pack({}, {}, max_chunk_bytes=100)
        sim_empty = simulate_streaming_wavefront_liveness({}, {}, empty)
        self.assertEqual(sim_empty["peak_ram_saving_pct"], 0.0)
        zero_res = cone_aware_skyline_pack({"a": [], "b": ["a"]}, {"a": 0, "b": 0}, max_chunk_bytes=100)
        self.assertEqual(simulate_streaming_wavefront_liveness({"a": [], "b": ["a"]}, {"a": 0, "b": 0}, zero_res)["peak_ram_saving_pct"], 0.0)
        big = cone_aware_skyline_pack({"x": [], "y": ["x"]}, {"x": 500, "y": 50}, max_chunk_bytes=100)
        sim_big = simulate_streaming_wavefront_liveness({"x": [], "y": ["x"]}, {"x": 500, "y": 50}, big)
        self.assertEqual(big["cross_chunk_node_edges"], sim_big["cross_chunk_node_edges"])
        self.assertEqual(big["minimal_hasse_chunk_edges"], sim_big["minimal_hasse_chunk_edges"])

        # Key-order permutation determinism & duplicate deps
        d_a = {"a": [], "b": ["a", "a"], "c": ["a"], "d": ["b", "c"]}
        d_b = dict(reversed(list(d_a.items())))
        s_ab = {k: 20 for k in d_a}
        self.assertEqual(cone_aware_skyline_pack(d_a, s_ab, max_chunk_bytes=50), cone_aware_skyline_pack(d_b, s_ab, max_chunk_bytes=50))

        # Extra strict validation checks
        class SneakyInt(int):
            pass

        for bad_args in (
            ({"a": []}, {"a": 10}, -1),
            ({"a": []}, {"a": 10}, np.bool_(True)),
            ({"a": []}, {"a": 10}, np.int64(100)),
            ({"a": []}, {"a": 10}, SneakyInt(100)),
            ({"a": []}, {"a": 10}, 100.0),
            ({"a": []}, {"a": np.bool_(True)}, 100),
            ({"a": []}, {"a": np.int64(1)}, 100),
            ({"   ": []}, {"   ": 1}, 100),
            ({" a": []}, {" a": 1}, 100),
            ({"a": ["a"]}, {"a": 1}, 100),
            ({"a": ["b"], "b": ["c"], "c": ["a"]}, {"a": 1, "b": 1, "c": 1}, 100),
        ):
            with self.assertRaises(ValueError):
                cone_aware_skyline_pack(bad_args[0], bad_args[1], max_chunk_bytes=bad_args[2])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_phase13_cone_aware_benchmark(max_chunk_bytes=True)  # type: ignore[arg-type]
        # Sanity confirm compute_hasse_redundant_edges is unchanged & consistent
        self.assertEqual(compute_hasse_redundant_edges({"top": {"mid", "r0"}, "mid": {"r0"}, "r0": set()}), [("top", "r0")])


class TestPhase13TriageAndHarvestReceipts(unittest.TestCase):
    @staticmethod
    def _verify_sha256_receipt(path: Path) -> dict:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            raise AssertionError(f"Expected JSON object in {path.name}, got {type(data).__name__}")
        receipt = data.get("receipt_sha256")
        if not isinstance(receipt, str):
            raise AssertionError(f"Missing string receipt_sha256 in {path.name}")
        core = {k: v for k, v in data.items() if k != "receipt_sha256"}
        rehash = hashlib.sha256(json.dumps(core, sort_keys=True).encode("utf-8")).hexdigest()
        if rehash != receipt:
            raise AssertionError(f"Receipt mismatch in {path.name}: {rehash} != {receipt}")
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
