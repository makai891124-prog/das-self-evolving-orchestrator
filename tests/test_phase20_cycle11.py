"""Unit, adversarial, -O-safety, 3-way disjoint-split & receipt tests for Phase 20 (Cycle 11)."""

from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

import orchestrator.power_sweep_dynamic_consumer_scheduler as p20_mod
from orchestrator.power_sweep_dynamic_consumer_scheduler import (
    ALL_POLICIES,
    DYN_MODES,
    HELDOUT_SEEDS,
    POWER_SWEEP_SEEDS,
    TRAIN_SEEDS,
    _paired_bootstrap_ci95,
    _paired_bootstrap_ci95_exact,
    _quantile_linear,
    dynamic_consumer_cone_skyline_pack,
    run_phase20_power_sweep,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)

ROOT = Path(__file__).resolve().parent.parent


def _verify_receipt(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    rec = data["receipt_sha256"]
    if type(rec) is not str or len(rec) != 64 or not all(c in "0123456789abcdef" for c in rec):
        raise AssertionError(f"bad receipt format in {path}")
    payload = {k: v for k, v in data.items() if k != "receipt_sha256"}
    got = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    if got != rec:
        raise AssertionError(f"receipt mismatch in {path}: {got} != {rec}")
    return data


class TestPhase20Cycle11(unittest.TestCase):
    def test_three_way_seed_splits_disjoint(self) -> None:
        self.assertEqual(len(TRAIN_SEEDS), 10)
        self.assertEqual(len(HELDOUT_SEEDS), 10)
        self.assertEqual(len(POWER_SWEEP_SEEDS), 50)
        self.assertTrue(set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS))
        self.assertTrue(set(TRAIN_SEEDS).isdisjoint(POWER_SWEEP_SEEDS))
        self.assertTrue(set(HELDOUT_SEEDS).isdisjoint(POWER_SWEEP_SEEDS))

    def test_ast_zero_assert_and_valueerror_guards(self) -> None:
        for rel in (
            "orchestrator/power_sweep_dynamic_consumer_scheduler.py",
            "tests/test_phase20_cycle11.py",
        ):
            src = (ROOT / rel).read_text(encoding="utf-8")
            tree = ast.parse(src)
            self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], rel)

        deps, sizes = build_100node_multicone_dag()
        for fn, args in (
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 0, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 10**9 + 1, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, True, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, float("nan"), "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "unknown_mode")),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, 123)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 5, 4)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 1, 0)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 1, 4, 1)),
            (dynamic_consumer_cone_skyline_pack, (deps, sizes, 12000, "dyn_dead_evict", 1, 4, True, 99)),
            (run_phase20_power_sweep, (0,)),
            (run_phase20_power_sweep, (12000, ("s1", "s1"))),
            (run_phase20_power_sweep, (12000, ())),
            (run_phase20_power_sweep, (12000, "ab")),
            (run_phase20_power_sweep, (12000, 123)),
            (run_phase20_power_sweep, (12000, ("x" * 257,))),
            (run_phase20_power_sweep, (12000, (" ",))),
            (run_phase20_power_sweep, (12000, ("s1",), 50)),
            (_paired_bootstrap_ci95, ([float("nan")], 10)),
            (_paired_bootstrap_ci95, ([1, 2], True)),
            (_paired_bootstrap_ci95, ([], 10)),
            (_quantile_linear, ([1, 2], 1, 0)),
            (_quantile_linear, ([1, 2], 3, 2)),
            (_quantile_linear, ([1, True], 1, 2)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        overlap = run_phase20_power_sweep(12000, seeds=("phase18_s01",), n_resamples=100)
        self.assertFalse(overlap["three_way_splits_disjoint"])

    def test_empty_dag_and_dynamic_consumer_sanity(self) -> None:
        for mode in DYN_MODES:
            empty_plan = dynamic_consumer_cone_skyline_pack({}, {}, 12000, mode=mode)
            self.assertEqual(empty_plan["chunks"], [])
            self.assertEqual(empty_plan["consumer_flushes"], 0)
            self.assertEqual(empty_plan["evict_saved_flushes"], 0)

        deps, sizes = build_100node_multicone_dag()
        all_nodes = set(deps) | set(sizes)
        for mode in DYN_MODES:
            plan = dynamic_consumer_cone_skyline_pack(deps, sizes, 12000, mode=mode)
            flat = [u for ch in plan["chunks"] for u in ch]
            self.assertEqual(len(flat), len(all_nodes))
            self.assertEqual(set(flat), all_nodes)
            sim = simulate_streaming_wavefront_liveness(deps, sizes, plan)
            self.assertGreater(sim["peak_resident_bytes"], 0)

    def test_phase20_receipts_and_honest_prereg_gate(self) -> None:
        sw = _verify_receipt(ROOT / "results" / "phase20_power_sweep_dynamic_consumer.json")
        self.assertEqual(sw["points_weight"], 0.0)
        self.assertTrue(sw["three_way_splits_disjoint"])
        self.assertEqual(sw["n_seeds"], 50)
        self.assertEqual(sw["n_shuffled_configs_per_policy"], 200)
        self.assertEqual(sw["policies"], list(ALL_POLICIES))
        for p in ALL_POLICIES:
            if p == "lazy":
                continue
            ov = sw["overall_vs_lazy"][p]
            self.assertEqual(ov["wins"] + ov["ties"] + ov["losses"], 200)
            b = ov["peak_diff_bootstrap"]
            self.assertEqual(b["resamples"], 10000)
            self.assertLessEqual(b["ci95_lower"], b["mean_diff"])
            self.assertLessEqual(b["mean_diff"], b["ci95_upper"])
            self.assertFalse(sw["prereg_gate"][p]["passes_prereg_gate"])

        q51 = _verify_receipt(ROOT / "results" / "phase20_mathpy_q51to60_scope_audit.json")
        self.assertEqual(q51["points_weight"], 0.0)
        self.assertEqual(q51["family_count"], 10)
        self.assertEqual(len(q51["families"]), 10)
        self.assertEqual(q51["contents_all_md_pdf_links"], 749)
        self.assertEqual(q51["contents_preprints_pdf_count"], 748)
        self.assertEqual(q51["yaml_pdf_count"], 199)
        self.assertEqual(sum(q51["matrix_counts"].values()), q51["unique_pdf_count"])
        self.assertTrue(all(f["formalized_in"] == [] for f in q51["families"]))
        self.assertTrue(all(f["points_weight"] == 0.0 for f in q51["families"]))
        for f in q51["families"]:
            ex = f["scope_excerpts"]
            self.assertTrue(isinstance(ex, list) and len(ex) >= 1)
            for s in ex:
                self.assertLessEqual(len(s), 240)
                self.assertNotIn("The following describes the scope", s)
                self.assertNotIn("../../preprints/", s)
        # Ensure strict disjointness from mathpy #1-#50
        prev_ids = {"238", "140", "227", "376", "087"}
        for fn in (
            "phase15_mathpy_next10_scope_audit.json",
            "phase16_mathpy_q16to25_scope_audit.json",
            "phase17_mathpy_q26to30_scope_audit.json",
            "phase18_mathpy_q31to40_scope_audit.json",
            "phase19_mathpy_q41to50_scope_audit.json",
        ):
            prev_ids.update(f["family_id"] for f in json.loads((ROOT / "results" / fn).read_text(encoding="utf-8"))["families"])
        q51_ids = {f["family_id"] for f in q51["families"]}
        self.assertTrue(prev_ids.isdisjoint(q51_ids))

        dr = _verify_receipt(ROOT / "results" / "phase20_29repo_drift_check.json")
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["checked_count"], 29)
        self.assertEqual(len(dr["repos"]), 29)
        self.assertIn("snapshot_utc", dr)
        self.assertIn("snapshot_note", dr)

        aud = _verify_receipt(ROOT / "results" / "phase20_5agent_adversarial_audit.json")
        self.assertIs(aud["external_human_peer_review"], False)
        self.assertEqual(aud["points_weight"], 0.0)
        self.assertEqual(aud["artifacts"]["phase20_power_sweep_dynamic_consumer_sha256"], sw["receipt_sha256"])
        self.assertEqual(aud["artifacts"]["phase20_mathpy_q51to60_scope_audit_sha256"], q51["receipt_sha256"])
        self.assertEqual(aud["artifacts"]["phase20_29repo_drift_check_sha256"], dr["receipt_sha256"])

        ledger_lines = [
            ln for ln in (ROOT / "datasets" / "problem_contour_ledger_v1.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()
        ]
        self.assertEqual(len(ledger_lines), 43)
        self.assertEqual(
            json.loads(ledger_lines[-1])["entry_hash"],
            "99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6",
        )

        # Live full 50-seed reproduction must match committed receipt SHA-256 bit-for-bit.
        live = run_phase20_power_sweep(12000)
        self.assertEqual(live["receipt_sha256"], sw["receipt_sha256"])

    def test_w10_opt_safety_adversarial_dags_and_types(self) -> None:
        class IntSub(int):
            pass

        # M1: evict_saved_flushes must remain 0 when flush_num/flush_den = 1/1 (no flush would fire).
        deps100, sizes100 = build_100node_multicone_dag()
        for mode in ("dyn_dead_evict", "dyn_consumer_t1_4"):
            plan_11 = dynamic_consumer_cone_skyline_pack(deps100, sizes100, 12000, mode=mode, flush_num=1, flush_den=1)
            self.assertEqual(plan_11["evict_saved_flushes"], 0, mode)
            self.assertEqual(plan_11["consumer_flushes"], 0, mode)

        # M2: cone_first=False must be honored in dyn_consumer_t1_4's fallback branch.
        # Build a 2-cone DAG where active_cone fills cur_chunk with 'r' (shared by u1),
        # neither u1 nor u2 fits, u1 has dep 'r' (in cur_chunk_set before flush), u2 has higher height/tie.
        m2_deps = {"r": [], "u1": ["r"], "u2": [], "z_top": ["u1", "u2"]}
        m2_sizes = {"r": 6, "u1": 6, "u2": 6, "z_top": 6}
        cf_true = dynamic_consumer_cone_skyline_pack(m2_deps, m2_sizes, 10, mode="dyn_consumer_t1_4", cone_first=True)
        cf_false = dynamic_consumer_cone_skyline_pack(m2_deps, m2_sizes, 10, mode="dyn_consumer_t1_4", cone_first=False)
        for pl in (cf_true, cf_false):
            flat = [u for ch in pl["chunks"] for u in ch]
            self.assertEqual(sorted(flat), ["r", "u1", "u2", "z_top"])
        self.assertIs(cf_true["cone_first"], True)
        self.assertIs(cf_false["cone_first"], False)

        # M3: exact integer hi_total drives prereg_gate even if rounded ci95_upper is -0.0.
        _, hi_neg = _paired_bootstrap_ci95_exact([-1], 10, seed=1)
        self.assertEqual(hi_neg, -1)
        fake_boot = {
            "n": 1,
            "sum_diff": -1,
            "mean_diff": -0.0,
            "min_diff": -1,
            "p25_diff": -1.0,
            "median_diff": -1.0,
            "p75_diff": -1.0,
            "p90_diff": -1.0,
            "max_diff": -1,
            "ci95_lower": -0.0,
            "ci95_upper": -0.0,
            "resamples": 100,
            "bootstrap_seed": 1,
        }
        with mock.patch.object(p20_mod, "_paired_bootstrap_ci95_exact", return_value=(fake_boot, -1)):
            gated = run_phase20_power_sweep(12000, seeds=("w10_m3_s1",), n_resamples=100)
        for p in ALL_POLICIES:
            if p == "lazy":
                continue
            self.assertTrue(gated["prereg_gate"][p]["overall_ci95_upper_lt_0"])
            self.assertTrue(all(gated["prereg_gate"][p]["per_scale_ci95_upper_lt_0"].values()))

        # Type, OverflowError, DoS, sortedness & whitespace guards.
        bad_calls = [
            (_quantile_linear, ([IntSub(1), 2], 1, 2)),
            (_quantile_linear, ([10**400], 1, 2)),
            (_quantile_linear, ([10**5000], 1, 2)),
            (_quantile_linear, ([5, 1], 1, 2)),
            (_quantile_linear, ([1] * 10001, 1, 2)),
            (_paired_bootstrap_ci95, ([IntSub(1), 2], 10)),
            (_paired_bootstrap_ci95, ([10**400, 10**400], 10)),
            (_paired_bootstrap_ci95, ([10**5000, 10**5000], 10)),
            (_paired_bootstrap_ci95, ([1] * 10001, 10)),
            (_paired_bootstrap_ci95, ([1, 2], 0)),
            (_paired_bootstrap_ci95, ([1, 2], 100001)),
            (_paired_bootstrap_ci95, ([1, 2], 10, -1)),
            (_paired_bootstrap_ci95, ([1, 2], 10, 2**63)),
            (dynamic_consumer_cone_skyline_pack, (deps100, sizes100, 12000, "dyn_dead_evict", 1, 4, True, "")),
            (dynamic_consumer_cone_skyline_pack, (deps100, sizes100, 12000, "dyn_dead_evict", 1, 4, True, " ")),
            (dynamic_consumer_cone_skyline_pack, (deps100, sizes100, 12000, "dyn_dead_evict", 1, 4, True, " lead")),
            (dynamic_consumer_cone_skyline_pack, (deps100, sizes100, 12000, "dyn_dead_evict", 1, 4, True, "x" * 257)),
            (dynamic_consumer_cone_skyline_pack, ({"a": ["b"], "b": ["a"]}, {"a": 1, "b": 1}, 10, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, ({"a": ["missing"]}, {"a": 1}, 10, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, ({"a": []}, {"a": -1}, 10, "dyn_dead_evict")),
            (dynamic_consumer_cone_skyline_pack, ({"a": ["a"]}, {"a": 1}, 10, "dyn_dead_evict")),
            (run_phase20_power_sweep, (12000, ("s1",), 100001)),
            (run_phase20_power_sweep, (12000, (" lead",), 100)),
        ]
        for fn, args in bad_calls:
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

        try:
            import numpy as np  # type: ignore

            with self.assertRaises(ValueError):
                _quantile_linear([np.int64(1)], 1, 2)  # type: ignore[list-item]
            with self.assertRaises(ValueError):
                _paired_bootstrap_ci95([np.int64(1)], 10)  # type: ignore[list-item]
        except ImportError:
            pass

        # Adversarial DAG shapes across all 3 DYN_MODES.
        oversized_deps = {"r": [], "big": ["r"], "t": ["big"]}
        oversized_sizes = {"r": 4, "big": 20, "t": 4}
        zero_deps = {"z0": [], "z1": ["z0"], "z2": ["z0", "z0", "z1"]}
        zero_sizes = {"z0": 0, "z1": 0, "z2": 0}
        crown_deps: dict[str, list[str]] = {}
        crown_sizes: dict[str, int] = {}
        for i in range(80):
            crown_deps[f"c{i}"] = []
            crown_sizes[f"c{i}"] = 10
        crown_deps["l0"] = [f"c{i}" for i in range(80)]
        crown_sizes["l0"] = 10
        for j in range(1, 200):
            crown_deps[f"l{j}"] = [f"l{j - 1}"]
            crown_sizes[f"l{j}"] = 10
        deep_deps = {f"d{i}": ([] if i == 0 else [f"d{i - 1}"]) for i in range(2500)}
        deep_sizes = {f"d{i}": 1 for i in range(2500)}

        for mode in DYN_MODES:
            for cf in (True, False):
                pl = dynamic_consumer_cone_skyline_pack(oversized_deps, oversized_sizes, 10, mode=mode, cone_first=cf)
                self.assertEqual([u for ch in pl["chunks"] for u in ch], ["r", "big", "t"])
            pl_z = dynamic_consumer_cone_skyline_pack(zero_deps, zero_sizes, 10, mode=mode)
            self.assertEqual(sorted(u for ch in pl_z["chunks"] for u in ch), ["z0", "z1", "z2"])
            pl_c = dynamic_consumer_cone_skyline_pack(crown_deps, crown_sizes, 120, mode=mode)
            self.assertEqual(len([u for ch in pl_c["chunks"] for u in ch]), 280)
            pl_d = dynamic_consumer_cone_skyline_pack(deep_deps, deep_sizes, 120, mode=mode)
            self.assertEqual(len([u for ch in pl_d["chunks"] for u in ch]), 2500)

        # Real python -B -O subprocess confirming assert stripping & ValueError enforcement.
        script = (
            "assert False, 'sanity: -O must strip asserts'\n"
            "import orchestrator.power_sweep_dynamic_consumer_scheduler as m\n"
            "for fn, args in [\n"
            "    (m._quantile_linear, ([5, 1], 1, 2)),\n"
            "    (m._quantile_linear, ([10**400], 1, 2)),\n"
            "    (m._paired_bootstrap_ci95, ([10**400], 10)),\n"
            "    (m.dynamic_consumer_cone_skyline_pack, ({'a': []}, {'a': 1}, 10, 'dyn_dead_evict', 1, 4, True, ' ')),\n"
            "]:\n"
            "    try:\n"
            "        fn(*args)\n"
            "    except ValueError:\n"
            "        pass\n"
            "    else:\n"
            "        raise SystemExit(f'Guard failed: {fn} {args}')\n"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-c", script],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
