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
    if rec != got:
        raise AssertionError(f"{path.name}: expected {rec}, got {got}")
    d["receipt_sha256"] = rec
    return d


class TestPhase16Cycle7(unittest.TestCase):
    def test_empty_oversized_whitespace_and_guards(self) -> None:
        import numpy as np

        class SneakyInt(int):
            pass

        class SneakyStr(str):
            pass

        empty = lazy_noflush_cone_skyline_pack({}, {}, 12000)
        self.assertEqual(empty["chunks"], [])
        self.assertEqual(empty["cross_chunk_node_edges"], 0)
        deps = {"a": [], "b": ["a"], "c": ["b"]}
        sizes = {"a": 50000, "b": 1000, "c": 1000}
        pk = lazy_noflush_cone_skyline_pack(deps, sizes, 12000)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])
        self.assertEqual(sum(len(c) for c in pk["chunks"]), 3)
        self.assertGreaterEqual(sim["peak_resident_bytes"], 50000)

        # Oversized middle node flushes cleanly into singleton chunk
        mid_d = {"a": [], "big": ["a"], "c": ["big"]}
        mid_s = {"a": 10, "big": 50000, "c": 10}
        mid_pk = lazy_noflush_cone_skyline_pack(mid_d, mid_s, 100)
        self.assertEqual(mid_pk["chunks"], [["a"], ["big"], ["c"]])

        # Zero-byte DAG & duplicate deps & dict-order permutation parity
        z_pk = lazy_noflush_cone_skyline_pack({"a": [], "b": ["a"]}, {"a": 0, "b": 0}, 100)
        self.assertEqual(simulate_streaming_wavefront_liveness({"a": [], "b": ["a"]}, {"a": 0, "b": 0}, z_pk)["peak_ram_saving_pct"], 0.0)
        da = {"a": [], "b": ["a", "a"], "c": ["a"], "d": ["b", "c"]}
        db = dict(reversed(list(da.items())))
        sa = {k: 20 for k in da}
        self.assertEqual(lazy_noflush_cone_skyline_pack(da, sa, 50), lazy_noflush_cone_skyline_pack(db, sa, 50))

        # Strict invalid-input matrix
        for bad_d, bad_s, bad_cap in (
            ({"": []}, {"": 10}, 100),
            ({" ": []}, {" ": 10}, 100),
            ({" a": []}, {" a": 10}, 100),
            ({"a ": []}, {"a ": 10}, 100),
            ({SneakyStr("a"): []}, {"a": 10}, 100),
            ({"a": ["ghost"]}, {"a": 10}, 100),
            ({"a": ["a"]}, {"a": 10}, 100),
            ({"a": ["b"], "b": ["a"]}, {"a": 10, "b": 10}, 100),
            ({"a": []}, {"a": True}, 100),
            ({"a": []}, {"a": np.bool_(True)}, 100),
            ({"a": []}, {"a": np.int64(10)}, 100),
            ({"a": []}, {"a": SneakyInt(10)}, 100),
            ({"a": []}, {"a": 10}, True),
            ({"a": []}, {"a": 10}, np.bool_(True)),
            ({"a": []}, {"a": 10}, np.int64(100)),
            ({"a": []}, {"a": 10}, SneakyInt(100)),
            ({"a": []}, {"a": 10}, 0),
        ):
            with self.assertRaises(ValueError):
                lazy_noflush_cone_skyline_pack(bad_d, bad_s, bad_cap)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_phase16_multiseed_benchmark(True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            run_phase16_multiseed_benchmark(SneakyInt(100))

    def test_w7_root_only_deferral_crown_and_many_cone_regressions(self) -> None:
        # Copilot #1 regression: root-only cone r1 MUST NOT outrank ready consumer cone c0_a
        rd = {"r0": [], "r1": [], "c0_a_0": ["r0"], "c0_a_1": ["c0_a_0"], "c1_b_0": ["r1"], "c1_b_1": ["c1_b_0"]}
        rs = {"r0": 100, "r1": 100, "c0_a_0": 200, "c0_a_1": 200, "c1_b_0": 200, "c1_b_1": 200}
        rpk = lazy_noflush_cone_skyline_pack(rd, rs, 250)
        rsim = simulate_streaming_wavefront_liveness(rd, rs, rpk)
        self.assertEqual(rpk["chunks"], [["r0"], ["c0_a_0"], ["c0_a_1"], ["r1"], ["c1_b_0"], ["c1_b_1"]])
        self.assertEqual(rsim["peak_resident_bytes"], 400)

        # Crown-chain (p=80, L=300): cached Hasse parity
        p, L = 80, 300
        cd = {f"ch_{i:03d}": ([] if i == 0 else [f"ch_{i - 1:03d}"]) for i in range(L)}
        for j in range(p):
            cd[f"lf_{j:03d}"] = [f"ch_{L - 1:03d}"]
        cd["apex"] = [f"ch_{L - 1:03d}"] + [f"lf_{j:03d}" for j in range(p)]
        cs = {k: 10 for k in cd}
        cpk = lazy_noflush_cone_skyline_pack(cd, cs, 10)
        csim = simulate_streaming_wavefront_liveness(cd, cs, cpk)
        self.assertTrue(csim["packing_order_valid"])
        self.assertTrue(csim["zero_residual_leak"])
        self.assertEqual(cpk["minimal_hasse_chunk_edges"], (L - 1) + 2 * p)
        self.assertEqual(csim["minimal_hasse_chunk_edges"], (L - 1) + 2 * p)

        # Many-cone chain (C=200): guards against cubic DFS regression
        mcd = {f"c{i:04d}_x_00": ([] if i == 0 else [f"c{i - 1:04d}_x_00"]) for i in range(200)}
        mcs = {k: 100 for k in mcd}
        mcpk = lazy_noflush_cone_skyline_pack(mcd, mcs, 100)
        mcsim = simulate_streaming_wavefront_liveness(mcd, mcs, mcpk)
        self.assertTrue(mcsim["zero_residual_leak"])
        self.assertEqual(mcpk["minimal_hasse_chunk_edges"], 199)

    def test_deep_chain_n2500_iterative_safety(self) -> None:
        n = 2500
        deps = {f"n{i}": ([] if i == 0 else [f"n{i - 1}"]) for i in range(n)}
        sizes = {f"n{i}": 100 for i in range(n)}
        pk = lazy_noflush_cone_skyline_pack(deps, sizes, 10000)
        self.assertEqual(sum(len(c) for c in pk["chunks"]), n)
        sim = simulate_streaming_wavefront_liveness(deps, sizes, pk)
        self.assertTrue(sim["packing_order_valid"])
        self.assertTrue(sim["zero_residual_leak"])
        self.assertEqual(pk["minimal_hasse_chunk_edges"], sim["minimal_hasse_chunk_edges"])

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
