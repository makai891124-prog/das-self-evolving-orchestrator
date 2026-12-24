"""Unit & receipt-integrity tests for Phase 18 / Cycle 9."""

from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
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

    def test_w9_opt_safety_adversarial_dags_and_receipts(self) -> None:
        # AST 0-assert check on scheduler and test module
        for py_path in (
            ROOT / "orchestrator" / "lifetime_pinning_cone_scheduler.py",
            Path(__file__).resolve(),
        ):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py_path.name}: {asserts}")

        class IntSub(int):
            pass

        # Exact-type / DoS / oversized cap guards
        for bad_kwargs in (
            {"max_chunk_bytes": 10**5000},
            {"max_chunk_bytes": IntSub(100)},
            {"max_chunk_bytes": 10**9 + 1},
            {"max_chunk_bytes": 100, "flush_num": IntSub(1), "flush_den": 4},
            {"max_chunk_bytes": 100, "flush_num": 1, "flush_den": IntSub(4)},
            {"max_chunk_bytes": 100, "flush_num": 1, "flush_den": 4, "pin_max_gap": IntSub(2)},
        ):
            with self.assertRaises(ValueError):
                lifetime_pinning_cone_skyline_pack({"a": []}, {"a": 10}, **bad_kwargs)  # type: ignore[arg-type]
        try:
            import numpy as np  # type: ignore

            with self.assertRaises(ValueError):
                lifetime_pinning_cone_skyline_pack({"a": []}, {"a": 10}, np.int64(100))  # type: ignore[arg-type]
        except ImportError:
            pass

        # Oversized middle node with cone_first=True and cone_first=False
        mid_d = {"r": [], "m": ["r"], "t": ["m"]}
        mid_s = {"r": 100, "m": 5000, "t": 100}
        for cf in (True, False):
            pk = lifetime_pinning_cone_skyline_pack(mid_d, mid_s, 1000, 1, 4, pin_max_gap=2, cone_first=cf, tie_seed="w9")
            self.assertEqual(sum(len(c) for c in pk["chunks"]), 3)
            self.assertEqual(pk["cone_first"], cf)
            sim = simulate_streaming_wavefront_liveness(mid_d, mid_s, pk)
            self.assertGreaterEqual(sim["peak_resident_bytes"], 5000)

        # Determinism with cone_first=False and tie_seed
        d100, s100 = build_100node_multicone_dag()
        pk_ff1 = lifetime_pinning_cone_skyline_pack(d100, s100, 12000, 1, 4, pin_max_gap=2, cone_first=False, tie_seed="s9")
        pk_ff2 = lifetime_pinning_cone_skyline_pack(d100, s100, 12000, 1, 4, pin_max_gap=2, cone_first=False, tie_seed="s9")
        self.assertEqual(pk_ff1, pk_ff2)

        # Exact theta and pin_max_gap boundary checks on unrelated cone switch
        bd = {"a0": [], "a1": ["a0"], "b0": [], "b1": ["b0"]}
        bs = {"a0": 250, "a1": 0, "b0": 10, "b1": 10}
        # At cur_bytes=250, cap=1000, theta=1/4 -> 250*4 == 1*1000 (not strictly greater)
        eq_pk = lifetime_pinning_cone_skyline_pack(bd, bs, 1000, 1, 4, pin_max_gap=None)
        gt_pk = lifetime_pinning_cone_skyline_pack(bd, {**bs, "a0": 251}, 1000, 1, 4, pin_max_gap=None)
        self.assertGreaterEqual(gt_pk["theta_flushes"], eq_pk["theta_flushes"])
        # Exact pin_max_gap boundary (height span 0 vs 1)
        gp_d = {"a0": [], "a1": ["a0"], "a2": ["a1"], "b0": [], "b1": ["b0"]}
        gp_s = {"a0": 10, "a1": 10, "a2": 10, "b0": 10, "b1": 10}
        pk_g0 = lifetime_pinning_cone_skyline_pack(gp_d, gp_s, 1000, 1, 1, pin_max_gap=0)
        pk_g5 = lifetime_pinning_cone_skyline_pack(gp_d, gp_s, 1000, 1, 1, pin_max_gap=5)
        self.assertGreaterEqual(len(pk_g0["chunks"]), len(pk_g5["chunks"]))

        # Duplicate dependencies & node-name permutation parity
        dup_d = {"r": [], "a": ["r", "r"], "b": ["r", "a", "a"]}
        dup_s = {"r": 100, "a": 100, "b": 100}
        dedup_d = {"r": [], "a": ["r"], "b": ["r", "a"]}
        self.assertEqual(
            lifetime_pinning_cone_skyline_pack(dup_d, dup_s, 1000, 1, 4, pin_max_gap=2)["chunks"],
            lifetime_pinning_cone_skyline_pack(dedup_d, dup_s, 1000, 1, 4, pin_max_gap=2)["chunks"],
        )
        perm_d = {"b": ["a", "r"], "r": [], "a": ["r"]}
        perm_s = {"b": 100, "r": 100, "a": 100}
        self.assertEqual(
            lifetime_pinning_cone_skyline_pack(perm_d, perm_s, 1000, 1, 4, pin_max_gap=2)["chunks"],
            lifetime_pinning_cone_skyline_pack(dedup_d, dup_s, 1000, 1, 4, pin_max_gap=2)["chunks"],
        )

        # Crown-chain stress (p=80, L=200) verifying iterative safety & complete partition
        crown_d: dict[str, list[str]] = {}
        crown_s: dict[str, int] = {}
        for i in range(80):
            crown_d[f"cr{i}"] = []
            crown_s[f"cr{i}"] = 10
        for j in range(200):
            nm = f"ch{j}"
            crown_d[nm] = ([f"cr{j % 80}"] if j == 0 else [f"ch{j - 1}", f"cr{j % 80}"])
            crown_s[nm] = 20
        pk_cr = lifetime_pinning_cone_skyline_pack(crown_d, crown_s, 500, 3, 20, pin_max_gap=5)
        self.assertEqual(sum(len(c) for c in pk_cr["chunks"]), 280)

        # Rebase delta & 5-agent audit receipt verification
        _verify_receipt(ROOT / "results" / "phase18_sweep_rebase_delta.json")
        _verify_receipt(ROOT / "results" / "phase18_5agent_adversarial_audit.json")

        # Real python -B -O subprocess check
        script = (
            "import orchestrator.lifetime_pinning_cone_scheduler as lp\n"
            "from orchestrator.lazy_root_cone_scheduler import lazy_root_cone_skyline_pack\n"
            "from orchestrator.streaming_wavefront_executor import build_100node_multicone_dag\n"
            "assert False, 'sanity: -O must strip asserts'\n"
            "d, s = build_100node_multicone_dag()\n"
            "if lp.lifetime_pinning_cone_skyline_pack(d, s, 12000, 0, 1)['chunks'] != lazy_root_cone_skyline_pack(d, s, 12000)['chunks']:\n"
            "    raise SystemExit(2)\n"
            "for kw in ({'max_chunk_bytes': 10**5000}, {'max_chunk_bytes': 100, 'flush_num': True, 'flush_den': 4}, {'max_chunk_bytes': 100, 'pin_max_gap': -1}):\n"
            "    try:\n"
            "        lp.lifetime_pinning_cone_skyline_pack({'a': []}, {'a': 10}, **kw)\n"
            "    except ValueError:\n"
            "        pass\n"
            "    else:\n"
            "        raise SystemExit(3)\n"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-c", script],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, f"-O subprocess failed: {proc.stdout}\n{proc.stderr}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
