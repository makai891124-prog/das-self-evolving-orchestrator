import unittest
from proofloop.review36 import *
from proofloop.scope.counter import verify_judge
from horizon10.radius import library, trade


class ScopeTests(unittest.TestCase):
    def test_pinned(self):
        self.assertEqual(seal36(), read(HERE / "freeze.json"))
        self.assertEqual(len(select()), 23)

    def test_scoped_criterion(self):
        self.assertFalse(reject(critic(), [0, 1], [1, 1]))
        self.assertTrue(reject(critic(), [0, 1, 2], [1, 1, 1]))
        self.assertIsNone(verify_judge(critic())["first"])
        self.assertTrue(
            all(
                c["first"] is not None
                for c in read(HERE / "counter.json")["tests"].values()
            )
        )

    def test_orphan(self):
        study = read(HERE / "compiled.json")
        self.assertEqual(study["all"][study["selected"]]["origin"], "reject1")
        self.assertNotIn("schedule1", menu())

    def test_budget(self):
        self.assertEqual(
            max(len(word) for row in menu().values() for word in row["words"]), 8
        )
        self.assertRaises(
            ValueError,
            program,
            decode("def schedule(n):\n return [0]*9", "schedule"),
            3,
        )
        self.assertEqual(
            bill({"checks": {"a": [0, 3], "b": [2, 2]}}, ["a", "b"]), (10, True)
        )

    def test_transition(self):
        self.assertEqual(mask([0, 1, 2], [1, 1, 1]), 5)
        self.assertEqual(mask([0, 1], [1, 1]), 1)
        self.assertFalse(broken({"checks": {"a": [1, 2]}}, "a"))

    def test_checkpoint(self):
        import json

        old = read(HERE / "router.json")["joint"]
        stored = json.dumps(old)
        pred, adj = update(old, {"bias": 1}, -1)
        self.assertEqual(json.dumps(old), stored)
        self.assertEqual(adj["seen"], old["seen"] + 1)
        self.assertEqual(pred, dot(old["weights"], {"bias": 1}) > 0)
        self.assertEqual(restore_online(json.loads(stored)).save(), old)

    def test_multi_round(self):
        all_stages = read(HERE / "stages.json") + [read(HERE / "router.json")]
        self.assertEqual(
            [d["joint"]["seen"] for d in all_stages], [960, 1920, 2880, 3840]
        )
        self.assertEqual(all_stages[-1]["risk"]["seen"], 842)
        self.assertEqual(
            len({tuple(sorted(d["joint"]["weights"].items())) for d in all_stages}), 4
        )

    def test_transfer(self):
        v = [(1, 0), (0, 1), (0, 0), (1, 1)]
        self.assertEqual(trade(v, [1, 1], [0, 1], [2], [0, 1])["depth"], -1)
        self.assertEqual(trade(v, [1, 1], [0, 1], [0], [0, 1])["depth"], 1)
        self.assertEqual(trade(v, [1, 1], [0, 1], [2], [0, 1, 3])["depth"], 0)

    def test_min_cover(self):
        self.assertEqual(library({0: {0, 1}, 1: {0, 2}, 2: {1, 2}})["n"], 2)
        self.assertEqual(library({0: {0, 1}, 1: {2, 1}, 2: {1}})["n"], 1)
