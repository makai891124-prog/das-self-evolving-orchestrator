import unittest
from copy import deepcopy
from proofloop import retest44 as t


class InducedProjection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = t.run()

    def test_remote(self):
        self.assertEqual(self.report, t.load(t.ROOT / "retest44.json"))
        self.assertFalse(self.report["passed"])
        self.assertEqual(self.report["native"]["main"]["total"]["converted"], 2)

    def test_no_unpaid_rewind(self):
        row = t.load(t.Q / "bits0.json")["0_0_0"][0]["main"]
        for k, bad in (("n", 55), ("hidden_gain", 42), ("a", -1)):
            r = deepcopy(row)
            r[k] = bad
            with self.assertRaises(AssertionError):
                t.check(r)

    def test_witness_selection(self):
        z = t.load(t.ROOT / "funnel44.json")
        for k, r in z.items():
            self.assertEqual(r["chosen"], 0)
            self.assertGreater(r["requires_hiding_gain"], 0)
            self.assertLessEqual(r["requires_hiding_gain"], r["feasible"])
            self.assertLessEqual(r["feasible"], r["offered"])
        self.assertEqual(z["0_main"]["requires_hiding_gain"], 31)

    def test_rule_budget(self):
        p = t.load(t.Q / "programs.json")
        self.assertEqual(p["recoverable"], 8)
        self.assertEqual(p["any_win"], 7)
        self.assertEqual(p["held_upper"], [3, 19, 1])
        self.assertEqual(len(p["programs"]), 4)
