"""Frozen control, terminal costs, comparison direction and development interventions."""

from copy import deepcopy
import unittest
from proofloop import review44 as r, expiry44


class PaidStopping(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = r.review()
        a = r.load(r.HERE / "cuts1.json")["1_0_0"]
        cls.x = a[8]["main"]

    def test_precommitment(self):
        self.assertEqual(self.report, r.load(r.ROOT / "review44.json"))
        self.assertFalse(any(self.report["pass"].values()))
        self.assertEqual(
            self.report["native"]["main"]["total"]["paired"]["old"], [22, 23, 851]
        )
        for mode in ("native", "mirror"):
            for arm in ("main", "bare"):
                t = self.report[mode][arm]["total"]
                self.assertEqual(t["relative"]["stale"], [0, 0, t["n"]])

    def test_twenty_training_digests(self):
        table = r.load(r.HERE / "meter.json")
        expected = {(a["tag"], a["b"]): a["sha"] for a in table["parts"]}
        q = r.load(r.HERE / "history.json")
        self.assertEqual(len(q), 10)
        self.assertEqual(
            {(t, int(b)): d for x in q.values() for t, b, d in x}, expected
        )
        self.assertEqual(len(expected), 20)
        self.assertEqual(table["calls"], 596218)

    def test_impossible_claim(self):
        self.assertEqual(1, r.dominates(self.x["test"]))
        for k, v in (("n", 0), ("hidden", 58), ("prefix", 55)):
            x = deepcopy(self.x)
            x[k] = v
            with self.assertRaises(AssertionError):
                r.check(x)
        x = deepcopy(self.x)
        x["trace"]["self"] = [0, 0]
        with self.assertRaises(AssertionError):
            r.check(x)
        x = deepcopy(self.x)
        x["test"]["paired"][3] = 2
        with self.assertRaises(AssertionError):
            r.check(x)

    def test_grouped_expiry(self):
        data = r.load(r.ROOT / "expiry44.json")
        self.assertEqual(
            data["attribution"], expiry44.attribution(data["opportunities"])
        )
        self.assertEqual(data["bounds"], expiry44.report(data["losses"]))
        self.assertEqual(data["bounds"]["pivot_defeat"]["n"], 23)

    def test_complete_projection(self):
        z = r.load(r.ROOT / "escape44.json")
        self.assertEqual(len(z["data"]), 23)
        self.assertEqual(z["metrics"]["at_pivot"]["best"], [7, 15, 1])
        for row in z["data"]:
            masks = {tuple(x["keep"]) for x in row["raw"]}
            self.assertEqual(len(masks), 2 ** (49 - row["n"]))
            self.assertEqual(len(masks), len(row["raw"]))
            self.assertTrue(all(g == -1 for g, f in row["raw"][0]["grid"]))

    def test_live_columns(self):
        w = r.load(r.HERE / "response.json")
        self.assertEqual(w["previous_live"], [])
        self.assertEqual([r["n"] for r in w["rounds"]], [372, 744, 1116, 1492, 1864])
        for t in w["rounds"]:
            self.assertTrue(all(s[0] in t["cols"] for s in t["found"]["full"].values()))
