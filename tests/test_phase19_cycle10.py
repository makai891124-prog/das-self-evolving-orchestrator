"""Unit, adversarial, -O-safety, disjoint-split & receipt tests for Phase 19 (Cycle 10)."""

from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path

from orchestrator.adaptive_scale_cone_scheduler import (
    HELDOUT_SEEDS,
    RULE_TABLES,
    TRAIN_SEEDS,
    adaptive_scale_cone_skyline_pack,
    extract_dag_scale_features,
    run_phase19_adaptive_scale_heldout_sweep,
    select_scale_params,
)
from orchestrator.streaming_wavefront_executor import build_100node_multicone_dag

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


class TestPhase19Cycle10(unittest.TestCase):
    def test_seed_splits_disjoint_and_rule_monotonicity(self) -> None:
        self.assertEqual(len(TRAIN_SEEDS), 10)
        self.assertEqual(len(HELDOUT_SEEDS), 10)
        self.assertTrue(set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS))
        # sel_mono_theta: weakly decreasing theta = fn / fd
        prev = None
        for n in (0, 100, 150, 151, 200, 350, 351, 500, 750, 751, 1000, 5000):
            fn, fd, gap = select_scale_params("sel_mono_theta", n)
            self.assertIsNone(gap)
            if prev is not None:
                pfn, pfd = prev
                self.assertLessEqual(fn * pfd, pfn * fd)
            prev = (fn, fd)
        # sel_mono_joint: weakly decreasing theta AND gap (None = +inf)
        prev_j = None
        for n in (0, 100, 150, 151, 200, 350, 351, 500, 1000):
            fn, fd, gap = select_scale_params("sel_mono_joint", n)
            if prev_j is not None:
                pfn, pfd, pgap = prev_j
                self.assertLessEqual(fn * pfd, pfn * fd)
                if pgap is None:
                    pass
                else:
                    self.assertIsNotNone(gap)
                    self.assertLessEqual(gap, pgap)
            prev_j = (fn, fd, gap)
        # sel_fitted_4tier exact tier check
        self.assertEqual(select_scale_params("sel_fitted_4tier", 100), (1, 1, None))
        self.assertEqual(select_scale_params("sel_fitted_4tier", 200), (1, 1, 2))
        self.assertEqual(select_scale_params("sel_fitted_4tier", 500), (1, 4, 0))
        self.assertEqual(select_scale_params("sel_fitted_4tier", 1000), (3, 20, None))

    def test_guards_and_zero_bare_asserts(self) -> None:
        for py_path in (
            ROOT / "orchestrator" / "adaptive_scale_cone_scheduler.py",
            Path(__file__).resolve(),
        ):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], f"Bare assert in {py_path.name}")
        deps, sizes = build_100node_multicone_dag()
        feats = extract_dag_scale_features(deps, sizes, 12000)
        self.assertEqual(feats["node_count"], 100)
        self.assertEqual(feats["total_bytes"], sum(sizes.values()))
        self.assertEqual(feats["bytes_per_cap_floor"], sum(sizes.values()) // 12000)
        plan = adaptive_scale_cone_skyline_pack(deps, sizes, 12000, "sel_fitted_4tier")
        self.assertEqual(plan["selected_params"], {"flush_num": 1, "flush_den": 1, "pin_max_gap": None})
        for fn, args in (
            (select_scale_params, ("unknown_rule", 100)),
            (select_scale_params, (123, 100)),
            (select_scale_params, ("sel_mono_theta", True)),
            (select_scale_params, ("sel_mono_theta", -1)),
            (select_scale_params, ("sel_mono_theta", float("nan"))),
            (extract_dag_scale_features, (deps, sizes, 0)),
            (extract_dag_scale_features, (deps, sizes, True)),
            (extract_dag_scale_features, (deps, sizes, float("inf"))),
            (run_phase19_adaptive_scale_heldout_sweep, (0,)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]

    def test_phase19_receipts_and_honest_heldout_gate(self) -> None:
        sw = _verify_receipt(ROOT / "results" / "phase19_adaptive_scale_heldout_sweep.json")
        self.assertEqual(sw["points_weight"], 0.0)
        self.assertTrue(sw["train_seeds_disjoint_from_heldout"])
        self.assertEqual(sw["train_summary"]["shuffled_config_count"], 40)
        self.assertEqual(sw["heldout_evaluation"]["shuffled_config_count"], 40)
        self.assertEqual(sw["train_summary"]["config_count"], 44)
        self.assertEqual(sw["heldout_evaluation"]["config_count"], 44)
        self.assertEqual(len(sw["heldout_evaluation"]["configs"]), 44)
        for rname in RULE_TABLES:
            self.assertTrue(sw["train_summary"]["selector_gate"][rname]["passes_joint_success_criterion"])
            self.assertFalse(sw["heldout_evaluation"]["selector_gate"][rname]["passes_joint_success_criterion"])
        live = run_phase19_adaptive_scale_heldout_sweep(12000)
        self.assertEqual(live["receipt_sha256"], sw["receipt_sha256"])

        q41 = _verify_receipt(ROOT / "results" / "phase19_mathpy_q41to50_scope_audit.json")
        self.assertEqual(q41["points_weight"], 0.0)
        self.assertEqual(q41["family_count"], 10)
        self.assertEqual(len(q41["families"]), 10)
        self.assertEqual(q41["unique_pdf_count"], 12)
        self.assertEqual(q41["matrix_counts"], {"YC": 5, "-C": 7, "Y-": 0, "--": 0})
        self.assertTrue(all(f["formalized_in"] == [] for f in q41["families"]))
        self.assertTrue(all(f["points_weight"] == 0.0 for f in q41["families"]))

        dr = _verify_receipt(ROOT / "results" / "phase19_29repo_drift_check.json")
        self.assertEqual(dr["points_weight"], 0.0)
        self.assertEqual(dr["checked_count"], 29)
        self.assertEqual(len(dr["repos"]), 29)
        self.assertIn("snapshot_utc", dr)
        self.assertIn("snapshot_note", dr)

        _verify_receipt(ROOT / "results" / "phase19_5agent_adversarial_audit.json")
        ledger = ROOT / "datasets" / "problem_contour_ledger_v1.jsonl"
        lines = [ln for ln in ledger.read_text(encoding="utf-8").splitlines() if ln.strip()]
        self.assertEqual(len(lines), 43)
        self.assertEqual(
            json.loads(lines[-1])["entry_hash"],
            "99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6",
        )

    def test_phase19_empty_dag_boundary(self) -> None:
        feats = extract_dag_scale_features({}, {}, 12000)
        self.assertEqual(feats["node_count"], 0)
        plan = adaptive_scale_cone_skyline_pack({}, {}, 12000, "sel_mono_theta")
        self.assertEqual(plan["chunks"], [])

    def test_w9_opt_safety_adversarial_dags_and_types(self) -> None:
        class IntSub(int):
            pass

        d100, s100 = build_100node_multicone_dag()
        # Exact-type / subclass / NumPy / DoS guards
        for fn, args in (
            (select_scale_params, ("sel_mono_theta", IntSub(100))),
            (select_scale_params, ("sel_mono_theta", 10**9 + 1)),
            (extract_dag_scale_features, (d100, s100, IntSub(12000))),
            (extract_dag_scale_features, (d100, s100, 10**5000)),
            (adaptive_scale_cone_skyline_pack, (d100, s100, 10**5000, "sel_mono_theta")),
            (adaptive_scale_cone_skyline_pack, (d100, s100, 12000, "sel_mono_theta", 0)),
            (adaptive_scale_cone_skyline_pack, (d100, s100, 12000, "sel_mono_theta", True, "x" * 257)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)  # type: ignore[arg-type]
        try:
            import numpy as np  # type: ignore

            with self.assertRaises(ValueError):
                extract_dag_scale_features(d100, s100, np.int64(12000))  # type: ignore[arg-type]
        except ImportError:
            pass

        # Invalid DAGs (cycle, missing dep, negative size)
        for bad_d, bad_s in (
            ({"a": ["b"], "b": ["a"]}, {"a": 10, "b": 10}),
            ({"a": ["missing"]}, {"a": 10}),
            ({"a": []}, {"a": -5}),
        ):
            with self.assertRaises(ValueError):
                adaptive_scale_cone_skyline_pack(bad_d, bad_s, 1000, "sel_mono_theta")

        # Oversized middle node cf=True/False & forwarding cone_first/tie_seed
        mid_d = {"r": [], "m": ["r"], "t": ["m"]}
        mid_s = {"r": 100, "m": 5000, "t": 100}
        for cf in (True, False):
            pk = adaptive_scale_cone_skyline_pack(mid_d, mid_s, 1000, "sel_fitted_4tier", cone_first=cf, tie_seed="w9")
            self.assertEqual(sum(len(c) for c in pk["chunks"]), 3)
            self.assertEqual(pk["cone_first"], cf)
            self.assertEqual(pk["rule_name"], "sel_fitted_4tier")

        # Zero-byte DAG
        z_d = {"x3": [], "x4": [], "x0": ["x4"], "x1": ["x4", "x0", "x3"], "x5": ["x1"], "x2": ["x1", "x3"]}
        z_s = {k: 0 for k in z_d}
        self.assertEqual(sum(len(c) for c in adaptive_scale_cone_skyline_pack(z_d, z_s, 100, "sel_mono_joint")["chunks"]), 6)

        # Duplicate dependencies & permutation parity
        dup_d = {"r": [], "a": ["r", "r"], "b": ["r", "a", "a"]}
        dup_s = {"r": 100, "a": 100, "b": 100}
        dedup_d = {"r": [], "a": ["r"], "b": ["r", "a"]}
        perm_d = {"b": ["a", "r"], "r": [], "a": ["r"]}
        base_pk = adaptive_scale_cone_skyline_pack(dedup_d, dup_s, 1000, "sel_mono_joint")
        self.assertEqual(adaptive_scale_cone_skyline_pack(dup_d, dup_s, 1000, "sel_mono_joint")["chunks"], base_pk["chunks"])
        self.assertEqual(adaptive_scale_cone_skyline_pack(perm_d, dup_s, 1000, "sel_mono_joint")["chunks"], base_pk["chunks"])

        # Crown-chain stress (p=80, L=200) & deep-chain n=2500 iterative safety
        crown_d: dict[str, list[str]] = {f"cr{i}": [] for i in range(80)}
        crown_s: dict[str, int] = {f"cr{i}": 10 for i in range(80)}
        for j in range(200):
            crown_d[f"ch{j}"] = ([f"cr{j % 80}"] if j == 0 else [f"ch{j - 1}", f"cr{j % 80}"])
            crown_s[f"ch{j}"] = 20
        self.assertEqual(sum(len(c) for c in adaptive_scale_cone_skyline_pack(crown_d, crown_s, 500, "sel_mono_joint")["chunks"]), 280)

        n = 2500
        deep_d = {f"n{i}": ([] if i == 0 else ([f"n{i - 1}"] if i < 25 else [f"n{i - 1}", f"n{i - 25}"])) for i in range(n)}
        deep_s = {f"n{i}": 100 for i in range(n)}
        self.assertEqual(sum(len(c) for c in adaptive_scale_cone_skyline_pack(deep_d, deep_s, 10000, "sel_fitted_4tier")["chunks"]), n)

        # Real python -B -O subprocess check
        script = (
            "import orchestrator.adaptive_scale_cone_scheduler as sc\n"
            "from orchestrator.streaming_wavefront_executor import build_100node_multicone_dag\n"
            "assert False, 'sanity: -O must strip asserts'\n"
            "d, s = build_100node_multicone_dag()\n"
            "p = sc.adaptive_scale_cone_skyline_pack(d, s, 12000, 'sel_fitted_4tier')\n"
            "if p['selected_params'] != {'flush_num': 1, 'flush_den': 1, 'pin_max_gap': None}:\n"
            "    raise SystemExit(2)\n"
            "for fn, args in ((sc.select_scale_params, ('bad', 10)), (sc.select_scale_params, ('sel_mono_theta', True)), (sc.extract_dag_scale_features, (d, s, 10**5000))):\n"
            "    try:\n"
            "        fn(*args)\n"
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
