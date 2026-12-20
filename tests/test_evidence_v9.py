import json
from pathlib import Path
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

from orchestrator.fast_math_target_scout import run_fast_parallel_math_scout
from proofloop import loop, challenge
from proofloop.tasks import tasks, translate


class TestEvidence(unittest.TestCase):
    def test_missing_summary_fields_allow_get_but_do_not_dispatch(self):
        class Client:
            def request(self, method, endpoint, **kwargs):
                if method != "GET":
                    raise AssertionError("unexpected write")
                if endpoint.endswith("desks"):
                    return {"desks": [{"slug": "demo", "open_tasks": 4}]}
                if endpoint.endswith("tasks"):
                    return {"tasks": [{"id": "L-0"}, {"id": "L-1"}, {"id": "L-2"},
                                      {"id": "L-x", "reported_users": 2}]}
                return dict(id=endpoint.split("/")[-1], desk="demo", parent_id="root",
                            statement="∀ n : Nat, n = n", imports=[], status="open",
                            reported_users=None if endpoint.endswith("0") else 0,
                            hard_flag=None if endpoint.endswith("1") else False)

        module = types.SimpleNamespace(build_client=lambda _: Client())
        with tempfile.TemporaryDirectory() as folder, \
             patch.dict(sys.modules, {"goldbach_cli.v3_control": module}), \
             patch.object(sys, "path", sys.path.copy()), \
             patch("orchestrator.fast_math_target_scout.resolve_portfolio_root", return_value=Path(folder)):
            root = Path(folder)
            (root / "goldbach-work/goldbach-proofs-cli").mkdir(parents=True)
            r = run_fast_parallel_math_scout(root, desks=["demo"])
            self.assertEqual(r["detail_probed_total"], 3)
            self.assertEqual(r["eligible_count"], 1)
            self.assertEqual(r["recommended_next_action"]["gap_id"], "L-2")
            self.assertEqual(r["missing_contest_evidence"], 1)
            self.assertEqual(r["points_weight"], 0.0)
            self.assertEqual(run_fast_parallel_math_scout(root, desks=["demo"], max_detail_probes=0)
                             ["detail_probed_total"], 0)

    def test_statement_and_manifest(self):
        self.assertEqual(len(list(tasks())), 6)
        self.assertEqual(len(list(challenge.load_test())), 4)
        with self.assertRaises(ValueError):
            translate("01", "(prove (par (a) (forall ((x a)) (= (unsafe x x) x))))")

    def test_stale_transfer_and_dedup(self):
        job = next(tasks())
        receipts, memory = [], {job.shape: "reuse"}
        with patch.object(loop, "compile_lean", return_value=("open_goal", "case u")):
            self.assertIsNone(loop.solve(job, memory, receipts.append))
        self.assertFalse(memory)
        self.assertEqual(receipts[0]["reason"], "transfer")
        self.assertLessEqual(len(receipts), loop.LIMIT)
        self.assertEqual(len({e["program_sha256"] for e in receipts}), len(receipts))

    def test_corrupt_chain_fails_before_kernel(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(loop, "compile_lean") as kernel:
            out = Path(folder)
            (out / "summary.json").write_text("{}")
            (out / "events.jsonl").write_text(json.dumps(dict(previous="not-a-head", hash="bad")))
            with self.assertRaises(ValueError):
                loop.replay(out)
            kernel.assert_not_called()
