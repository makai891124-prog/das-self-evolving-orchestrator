"""Phase 15 / Cycle 6 unit, fuzz, deep-chain, shuffled-name, audit, and protected-ledger tests."""

from __future__ import annotations

import hashlib
import json
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from orchestrator.packed_root_cone_scheduler import (
    build_1000node_16cone_dag,
    packed_root_cone_skyline_pack,
    relabel_dag_shuffled_names,
    run_phase15_packed_root_cone_benchmark,
)
from orchestrator.streaming_wavefront_executor import simulate_streaming_wavefront_liveness


class TestPhase15Cycle6(unittest.TestCase):
    def test_empty_oversized_whitespace_and_guards(self) -> None:
        import numpy as np

        class SneakyInt(int):
            pass

        class SneakyStr(str):
            pass

        empty = packed_root_cone_skyline_pack({}, {}, max_chunk_bytes=100)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["compacted_micro_roots"], 0)

        # Zero-byte nodes & explicit oversized singleton chunk & max_chunk_bytes=1
        z_pk = packed_root_cone_skyline_pack({"a": [], "b": ["a"]}, {"a": 0, "b": 0}, max_chunk_bytes=100)
        z_sim = simulate_streaming_wavefront_liveness({"a": [], "b": ["a"]}, {"a": 0, "b": 0}, z_pk)
        self.assertEqual(z_sim["peak_ram_saving_pct"], 0.0)
        ovr = packed_root_cone_skyline_pack({"r": [], "big": ["r"], "c": ["big"]}, {"r": 10, "big": 500, "c": 10}, max_chunk_bytes=100)
        self.assertIn(["big"], ovr["chunks"])
        for ch in ovr["chunks"]:
            if ch != ["big"]:
                self.assertLessEqual(sum({"r": 10, "big": 500, "c": 10}[u] for u in ch), 100)
        cap1 = packed_root_cone_skyline_pack({"a": [], "b": ["a"]}, {"a": 1, "b": 1}, max_chunk_bytes=1)
        cap1_sim = simulate_streaming_wavefront_liveness({"a": [], "b": ["a"]}, {"a": 1, "b": 1}, cap1)
        self.assertTrue(cap1_sim["packing_order_valid"])
        self.assertTrue(cap1_sim["zero_residual_leak"])

        # Strict invalid-input matrix
        for bad_d, bad_s, bad_cap in (
            ({"": []}, {"": 10}, 100),
            ({" ": []}, {" ": 10}, 100),
            ({"\t\n": []}, {"\t\n": 10}, 100),
            ({" a": []}, {" a": 10}, 100),
            ({"a ": []}, {"a ": 10}, 100),
            ({"\ta": []}, {"\ta": 10}, 100),
            ({"a\n": []}, {"a\n": 10}, 100),
            ({SneakyStr("a"): []}, {"a": 10}, 100),
            ({b"a": []}, {b"a": 10}, 100),
            ({"a": "b"}, {"a": 1, "b": 1}, 100),
            ({"a": {"b": 1}}, {"a": 1, "b": 1}, 100),
            ({"a": None}, {"a": 1}, 100),
            ({"a": ["ghost"]}, {"a": 1}, 100),
            ({"a": ["a"]}, {"a": 1}, 100),
            ({"a": ["b"], "b": ["a"]}, {"a": 1, "b": 1}, 100),
            ({"a": []}, {"a": True}, 100),
            ({"a": []}, {"a": np.bool_(True)}, 100),
            ({"a": []}, {"a": np.int64(1)}, 100),
            ({"a": []}, {"a": SneakyInt(1)}, 100),
            ({"a": []}, {"a": 10}, 0),
            ({"a": []}, {"a": 10}, -5),
            ({"a": []}, {"a": 10}, True),
            ({"a": []}, {"a": 10}, np.bool_(True)),
            ({"a": []}, {"a": 10}, np.int64(100)),
            ({"a": []}, {"a": 10}, SneakyInt(100)),
        ):
            with self.assertRaises(ValueError):
                packed_root_cone_skyline_pack(bad_d, bad_s, max_chunk_bytes=bad_cap)  # type: ignore[arg-type]

        # relabel_dag_shuffled_names validation
        for bad_seed in ("", " seed", "seed ", SneakyStr("s"), 123):
            with self.assertRaises(ValueError):
                relabel_dag_shuffled_names({"a": []}, {"a": 1}, seed=bad_seed)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            relabel_dag_shuffled_names({"a": ["b"], "b": ["a"]}, {"a": 1, "b": 1})
        with self.assertRaises(ValueError):
            relabel_dag_shuffled_names({"a": []}, {"a": True})  # type: ignore[dict-item]

        # Dict-order permutation invariance & duplicate deps
        da = {"a": [], "b": ["a", "a"], "c": ["a"], "d": ["b", "c"]}
        db = dict(reversed(list(da.items())))
        sa = {k: 20 for k in da}
        self.assertEqual(packed_root_cone_skyline_pack(da, sa, max_chunk_bytes=50), packed_root_cone_skyline_pack(db, sa, max_chunk_bytes=50))

        # Fuzz 40 random DAGs with oversized nodes (both roots and internal)
        rng = random.Random(20261221)
        for trial in range(40):
            n = rng.randint(5, 22)
            deps = {}
            sizes = {}
            for i in range(n):
                u = f"n{i}"
                deps[u] = [f"n{j}" for j in range(i) if rng.random() < 0.25]
                sizes[u] = rng.choice([50, 200, 1500, 5000])
            cap = 1000
            pk = packed_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=cap)
            sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
            self.assertTrue(sim["packing_order_valid"], f"trial {trial}")
            self.assertTrue(sim["zero_residual_leak"], f"trial {trial}")

    def test_deep_chain_n2500_iterative_safety(self) -> None:
        n = 2500
        deps = {f"d{i:04d}": ([f"d{i - 1:04d}"] if i > 0 else []) + ([f"d{i - 7:04d}"] if i >= 7 and i % 100 == 0 else []) for i in range(n)}
        sizes = {f"d{i:04d}": 100 + (i % 17) for i in range(n)}
        pk = packed_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=2000)
        flat = [u for ch in pk["chunks"] for u in ch]
        self.assertEqual(len(flat), n)
        self.assertEqual(len(set(flat)), n)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])

    def test_w6_crown_chain_and_many_cone_incremental_speedup_guard(self) -> None:
        # Crown-chain (p=80, L=300): cached Hasse reduction parity
        p, L = 80, 300
        c_deps = {f"ch_{i:03d}": ([] if i == 0 else [f"ch_{i - 1:03d}"]) for i in range(L)}
        for j in range(p):
            c_deps[f"lf_{j:03d}"] = [f"ch_{L - 1:03d}"]
        c_deps["apex"] = [f"ch_{L - 1:03d}"] + [f"lf_{j:03d}" for j in range(p)]
        c_sizes = {k: 10 for k in c_deps}
        c_pk = packed_root_cone_skyline_pack(c_deps, c_sizes, max_chunk_bytes=10)
        c_sim = simulate_streaming_wavefront_liveness(c_deps, c_sizes, c_pk)
        self.assertTrue(c_sim["packing_order_valid"])
        self.assertTrue(c_sim["zero_residual_leak"])
        self.assertEqual(c_pk["minimal_hasse_chunk_edges"], (L - 1) + 2 * p)
        self.assertEqual(c_sim["minimal_hasse_chunk_edges"], (L - 1) + 2 * p)

        # Many-cone chain (C=200): guards against cubic _unscheduled_prereqs regression
        mc_deps = {f"c{i:04d}_x_00": ([] if i == 0 else [f"c{i - 1:04d}_x_00"]) for i in range(200)}
        mc_sizes = {k: 100 for k in mc_deps}
        mc_pk = packed_root_cone_skyline_pack(mc_deps, mc_sizes, max_chunk_bytes=100)
        mc_sim = simulate_streaming_wavefront_liveness(mc_deps, mc_sizes, mc_pk)
        self.assertTrue(mc_sim["zero_residual_leak"])
        self.assertEqual(mc_pk["minimal_hasse_chunk_edges"], 199)

    def test_1000node_dag_and_shuffled_relabeling(self) -> None:
        from orchestrator.cone_aware_streaming_scheduler import _compute_cone_ids

        deps, sizes = build_1000node_16cone_dag()
        self.assertEqual(len(deps), 1000)
        self.assertEqual(len(sizes), 1000)
        sdeps, ssizes = relabel_dag_shuffled_names(deps, sizes)
        self.assertEqual(len(sdeps), 1000)
        self.assertEqual(sum(len(v) for v in sdeps.values()), sum(len(v) for v in deps.values()))
        self.assertEqual(sum(ssizes.values()), sum(sizes.values()))
        # Verify exact graph isomorphism under the deterministic seed mapping
        mapping = {u: f"n_{hashlib.sha256(f'phase15_adv_shuffle_v1:{u}'.encode('utf-8')).hexdigest()[:10]}" for u in deps}
        for u, ds in deps.items():
            self.assertEqual(ssizes[mapping[u]], sizes[u])
            self.assertEqual(sdeps[mapping[u]], sorted(mapping[d] for d in ds))
        # Document end-to-end name sensitivity explicitly: n_<10hex> collapses prefix cones (48 -> 32)
        orig_cones = len(set(_compute_cone_ids(sorted(deps), {u: set(ds) for u, ds in deps.items()}).values()))
        shuf_cones = len(set(_compute_cone_ids(sorted(sdeps), {u: set(ds) for u, ds in sdeps.items()}).values()))
        self.assertEqual((orig_cones, shuf_cones), (48, 32))
        s_pk = packed_root_cone_skyline_pack(sdeps, ssizes, max_chunk_bytes=12000)
        s_sim = simulate_streaming_wavefront_liveness(sdeps, ssizes, s_pk)
        self.assertTrue(s_sim["packing_order_valid"])
        self.assertTrue(s_sim["zero_residual_leak"])

    def test_archived_phase15_benchmark_receipt_and_16_configs(self) -> None:
        path = ROOT / "results" / "phase15_packed_root_cone_benchmark.json"
        archived = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(archived["total_configs"], 16)
        self.assertEqual(archived["shuffled_configs"], 4)
        body = {k: v for k, v in archived.items() if k != "receipt_sha256"}
        self.assertEqual(
            hashlib.sha256(json.dumps(body, sort_keys=True).encode("utf-8")).hexdigest(),
            archived["receipt_sha256"],
        )
        live = run_phase15_packed_root_cone_benchmark()
        self.assertEqual(live, archived)
        self.assertEqual(json.dumps(live, sort_keys=True), json.dumps(archived, sort_keys=True))
        for cfg in live["configs"]:
            for m in ("wavefront_skyline", "naive_lex_topo", "cone_aware_skyline", "lazy_root_cone_skyline", "packed_root_cone_skyline"):
                self.assertTrue(cfg[m]["packing_order_valid"])
                self.assertTrue(cfg[m]["zero_residual_leak"])
            pk = cfg["packed_root_cone_skyline"]
            self.assertEqual(cfg["deltas"]["packed_minus_wavefront_peak_bytes"], pk["peak_resident_bytes"] - cfg["wavefront_skyline"]["peak_resident_bytes"])
            self.assertEqual(cfg["deltas"]["packed_minus_naive_peak_bytes"], pk["peak_resident_bytes"] - cfg["naive_lex_topo"]["peak_resident_bytes"])
            self.assertEqual(cfg["deltas"]["packed_minus_lazy_peak_bytes"], pk["peak_resident_bytes"] - cfg["lazy_root_cone_skyline"]["peak_resident_bytes"])
        self.assertEqual(live["summary_counts"]["packed_fewer_or_equal_chunks_than_lazy"], 16)
        self.assertEqual(live["summary_counts"]["packed_lower_peak_than_wavefront"], 16)

    def test_mathpy_next10_and_29repo_drift_receipts(self) -> None:
        mp = json.loads((ROOT / "results" / "phase15_mathpy_next10_scope_audit.json").read_text(encoding="utf-8"))
        self.assertEqual(mp["points_weight"], 0.0)
        self.assertEqual(len(mp["families"]), 10)
        self.assertEqual(mp["yaml_pdf_count"], 199)
        self.assertEqual(mp["contents_pdf_count"], 748)
        self.assertEqual(mp["total_unique_pdf_refs_in_next10"], 28)
        self.assertEqual(mp["matrix_totals"], {"YC": 13, "-C": 15, "Y-": 0, "--": 0})
        for f in mp["families"]:
            self.assertEqual(f["points_weight"], 0.0)
            self.assertEqual(f["formalized_in"], [])
        mp_body = {k: v for k, v in mp.items() if k != "receipt_sha256"}
        self.assertEqual(
            hashlib.sha256(json.dumps(mp_body, sort_keys=True).encode("utf-8")).hexdigest(),
            mp["receipt_sha256"],
        )

        dr = json.loads((ROOT / "results" / "phase15_29repo_drift_check.json").read_text(encoding="utf-8"))
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["baseline_repo_count"], 29)
        self.assertEqual(len(dr["repos"]), 29)
        dr_body = {k: v for k, v in dr.items() if k != "receipt_sha256"}
        self.assertEqual(
            hashlib.sha256(json.dumps(dr_body, sort_keys=True).encode("utf-8")).hexdigest(),
            dr["receipt_sha256"],
        )

    def test_protected_contour_ledger_untouched(self) -> None:
        ledger_path = ROOT / "datasets" / "problem_contour_ledger_v1.jsonl"
        lines = [ln for ln in ledger_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(lines), 43)
        head = json.loads(lines[-1])
        self.assertEqual(
            head["entry_hash"],
            "99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
