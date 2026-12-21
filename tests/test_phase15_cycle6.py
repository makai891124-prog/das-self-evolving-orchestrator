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
        empty = packed_root_cone_skyline_pack({}, {}, max_chunk_bytes=100)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["compacted_micro_roots"], 0)

        # Whitespace node keys rejected
        for bad_key in ("", " ", "\t\n"):
            with self.assertRaises(ValueError):
                packed_root_cone_skyline_pack({bad_key: []}, {bad_key: 10}, max_chunk_bytes=100)
        # Non-positive / bool max_chunk_bytes rejected
        for bad_cap in (0, -5, True):
            with self.assertRaises(ValueError):
                packed_root_cone_skyline_pack({"a": []}, {"a": 10}, max_chunk_bytes=bad_cap)  # type: ignore[arg-type]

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

    def test_1000node_dag_and_shuffled_relabeling(self) -> None:
        deps, sizes = build_1000node_16cone_dag()
        self.assertEqual(len(deps), 1000)
        self.assertEqual(len(sizes), 1000)
        sdeps, ssizes = relabel_dag_shuffled_names(deps, sizes)
        self.assertEqual(len(sdeps), 1000)
        self.assertEqual(sum(len(v) for v in sdeps.values()), sum(len(v) for v in deps.values()))
        self.assertEqual(sum(ssizes.values()), sum(sizes.values()))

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
        self.assertEqual(live["receipt_sha256"], archived["receipt_sha256"])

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
