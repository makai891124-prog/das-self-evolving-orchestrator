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
    run_phase14_lazy_root_cone_benchmark,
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
        self.assertEqual(sum(sizes.values()), 766864)
        self.assertEqual(sum(len(ds) for ds in deps.values()), 974)
        self.assertEqual(pack["cross_chunk_node_edges"], sim["cross_chunk_node_edges"])
        self.assertEqual(pack["minimal_hasse_chunk_edges"], sim["minimal_hasse_chunk_edges"])

    def test_benchmark_json_9configs_receipt_and_honest_tradeoffs(self) -> None:
        p = ROOT / "results" / "phase14_lazy_root_cone_benchmark.json"
        archived = json.loads(p.read_text(encoding="utf-8"))
        self.assertEqual(archived["schema"], "phase14_lazy_root_cone_benchmark.v1")
        self.assertEqual(archived["total_configs"], 9)
        self.assertEqual(len(archived["configs"]), 9)
        core = {k: v for k, v in archived.items() if k != "receipt_sha256"}
        rehash = hashlib.sha256(json.dumps(core, sort_keys=True).encode("utf-8")).hexdigest()
        self.assertEqual(archived["receipt_sha256"], rehash)
        r1 = run_phase14_lazy_root_cone_benchmark()
        r2 = run_phase14_lazy_root_cone_benchmark()
        self.assertEqual(r1, r2)
        self.assertEqual(archived, r1)
        self.assertEqual(json.dumps(archived, sort_keys=True), json.dumps(r1, sort_keys=True))
        for cfg in r1["configs"]:
            for m in ("wavefront_skyline", "naive_lex_topo", "cone_aware_skyline", "lazy_root_cone_skyline"):
                self.assertTrue(cfg[m]["packing_order_valid"])
                self.assertTrue(cfg[m]["zero_residual_leak"])
            wf, nv, ca, lz = (
                cfg["wavefront_skyline"],
                cfg["naive_lex_topo"],
                cfg["cone_aware_skyline"],
                cfg["lazy_root_cone_skyline"],
            )
            self.assertEqual(cfg["deltas"]["lazy_minus_wavefront_peak_bytes"], lz["peak_resident_bytes"] - wf["peak_resident_bytes"])
            self.assertEqual(cfg["deltas"]["lazy_minus_naive_peak_bytes"], lz["peak_resident_bytes"] - nv["peak_resident_bytes"])
            self.assertEqual(cfg["deltas"]["lazy_minus_cone_aware_peak_bytes"], lz["peak_resident_bytes"] - ca["peak_resident_bytes"])

    def test_deep_chain_with_top_chord_no_recursion_error(self) -> None:
        for n, expected_he in ((1500, 149), (2500, 249)):
            deps = {f"n{i:04d}": ([] if i == 0 else ([f"n{i - 1:04d}", "n0000"] if i == n - 1 else [f"n{i - 1:04d}"])) for i in range(n)}
            sizes = {f"n{i:04d}": 100 for i in range(n)}
            pack = lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=1000)
            sim = simulate_streaming_wavefront_liveness(deps, sizes, pack)
            self.assertEqual(sum(len(c) for c in pack["chunks"]), n)
            self.assertTrue(sim["packing_order_valid"])
            self.assertTrue(sim["zero_residual_leak"])
            self.assertEqual(pack["cross_chunk_node_edges"], sim["cross_chunk_node_edges"])
            self.assertEqual(pack["minimal_hasse_chunk_edges"], expected_he)
            self.assertEqual(sim["minimal_hasse_chunk_edges"], expected_he)

    def test_w5_crown_chain_many_cone_empty_zero_and_permutation_parity(self) -> None:
        # Crown-chain (p=80, L=300): exercises cached Hasse reduction
        p, L = 80, 300
        c_deps = {f"ch_{i:03d}": ([] if i == 0 else [f"ch_{i - 1:03d}"]) for i in range(L)}
        for j in range(p):
            c_deps[f"lf_{j:03d}"] = [f"ch_{L - 1:03d}"]
        c_deps["apex"] = [f"ch_{L - 1:03d}"] + [f"lf_{j:03d}" for j in range(p)]
        c_sizes = {k: 10 for k in c_deps}
        c_pack = lazy_root_cone_skyline_pack(c_deps, c_sizes, max_chunk_bytes=10)
        c_sim = simulate_streaming_wavefront_liveness(c_deps, c_sizes, c_pack)
        self.assertTrue(c_sim["packing_order_valid"])
        self.assertTrue(c_sim["zero_residual_leak"])
        self.assertEqual(c_pack["minimal_hasse_chunk_edges"], (L - 1) + 2 * p)
        self.assertEqual(c_sim["minimal_hasse_chunk_edges"], (L - 1) + 2 * p)

        # Many-cone chain (C=200): guards against cubic _unscheduled_prereqs regression
        mc_deps = {f"c{i:04d}_x_00": ([] if i == 0 else [f"c{i - 1:04d}_x_00"]) for i in range(200)}
        mc_sizes = {k: 100 for k in mc_deps}
        mc_pack = lazy_root_cone_skyline_pack(mc_deps, mc_sizes, max_chunk_bytes=100)
        mc_sim = simulate_streaming_wavefront_liveness(mc_deps, mc_sizes, mc_pack)
        self.assertTrue(mc_sim["zero_residual_leak"])
        self.assertEqual(mc_pack["minimal_hasse_chunk_edges"], 199)

        # Empty & zero-byte DAG parity (peak_ram_saving_pct == 0.0)
        emp = lazy_root_cone_skyline_pack({}, {}, max_chunk_bytes=100)
        self.assertEqual(simulate_streaming_wavefront_liveness({}, {}, emp)["peak_ram_saving_pct"], 0.0)
        z_deps, z_sizes = {"a": [], "b": ["a"]}, {"a": 0, "b": 0}
        z_pack = lazy_root_cone_skyline_pack(z_deps, z_sizes, max_chunk_bytes=100)
        self.assertEqual(simulate_streaming_wavefront_liveness(z_deps, z_sizes, z_pack)["peak_ram_saving_pct"], 0.0)

        # Key-order permutation determinism & duplicate dependencies
        d_a = {"a": [], "b": ["a", "a"], "c": ["a"], "d": ["b", "c"]}
        d_b = dict(reversed(list(d_a.items())))
        s_ab = {k: 20 for k in d_a}
        self.assertEqual(lazy_root_cone_skyline_pack(d_a, s_ab, max_chunk_bytes=50), lazy_root_cone_skyline_pack(d_b, s_ab, max_chunk_bytes=50))

    def test_strict_input_guards(self) -> None:
        import numpy as np

        class SneakyInt(int):
            pass

        class SneakyStr(str):
            pass

        for bad_d, bad_s, bad_cap in (
            ({"a": []}, {"a": 1}, 0),
            ({"a": []}, {"a": 1}, -1),
            ({"a": []}, {"a": 1}, True),
            ({"a": []}, {"a": 1}, np.bool_(True)),
            ({"a": []}, {"a": 1}, np.int64(100)),
            ({"a": []}, {"a": 1}, SneakyInt(100)),
            ({"a": []}, {"a": 1}, 100.0),
            ([], {"a": 1}, 10),
            ({"a": []}, [], 10),
            ({"": []}, {"": 1}, 10),
            ({"   ": []}, {"   ": 1}, 10),
            ({" a": []}, {" a": 1}, 10),
            ({"a ": []}, {"a ": 1}, 10),
            ({"\ta": []}, {"\ta": 1}, 10),
            ({"a\n": []}, {"a\n": 1}, 10),
            ({"a": [" b"], " b": []}, {"a": 1, " b": 1}, 10),
            ({"a": []}, {" a": 1}, 10),
            ({SneakyStr("a"): []}, {"a": 1}, 10),
            ({b"a": []}, {b"a": 1}, 10),
            ({"a": "b"}, {"a": 1, "b": 1}, 10),
            ({"a": b"b"}, {"a": 1, "b": 1}, 10),
            ({"a": {"b": 1}}, {"a": 1, "b": 1}, 10),
            ({"a": None}, {"a": 1}, 10),
            ({"a": ["ghost"]}, {"a": 1}, 10),
            ({"a": ["a"]}, {"a": 1}, 10),
            ({"a": ["b"], "b": ["a"]}, {"a": 1, "b": 1}, 10),
            ({"a": ["b"], "b": ["c"], "c": ["a"]}, {"a": 1, "b": 1, "c": 1}, 10),
            ({"a": []}, {"a": -1}, 10),
            ({"a": []}, {"a": True}, 10),
            ({"a": []}, {"a": np.bool_(True)}, 10),
            ({"a": []}, {"a": np.int64(1)}, 10),
            ({"a": []}, {"a": SneakyInt(1)}, 10),
            ({"a": []}, {"a": 1.0}, 10),
        ):
            with self.assertRaises(ValueError):
                lazy_root_cone_skyline_pack(bad_d, bad_s, max_chunk_bytes=bad_cap)  # type: ignore[arg-type]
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
        for r in data["repos"]:
            self.assertEqual(len(r["head_sha"]), 40)
            self.assertIn("is_fork", r)
            self.assertIn("is_private", r)
            self.assertIs(type(r["is_fork"]), bool)
            self.assertIs(type(r["is_private"]), bool)
            for kp, code in r["key_path_http_status"].items():
                self.assertEqual(code, 200, f"Non-200 on {r['repo']}:{kp} -> {code}")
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
            self.assertIn("cev_v2_score", f)
            self.assertEqual(f.get("cev_v2_score_provenance"), "phase13_mathpy_complete_triage.json")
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
