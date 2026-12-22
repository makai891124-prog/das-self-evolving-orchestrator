"""No imports of the training pipeline, live models or network."""

import unittest
from copy import deepcopy
from proofloop import review43 as r


class Observe43(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = r.review43()
        cls.sample = r.load(r.HERE / "regression1.json")["1_0_0"][22]["main"]

    def test_frozen_independent_replay(self):
        self.assertEqual(self.report, r.load(r.ROOT / "review43.json"))
        self.assertFalse(self.report["stable"] or self.report["expanded"])
        self.assertEqual(
            sum(
                a["total"]["forks"]
                for k in ("native", "mirror")
                for a in [self.report[k]["main"], self.report[k]["bare"]]
            ),
            415008,
        )

    def test_counterexample(self):
        x = self.sample
        self.assertEqual(x["counts"][x["plan"] // 4]["viable"], [0, 1, 0, 0])
        self.assertEqual(x["plan"], 0)
        self.assertEqual(x["delta"]["old"], -1)

    def test_false_progress(self):
        for key, v in [("enabled", 0), ("queries", 0), ("plan", 15), ("n", 0)]:
            x = deepcopy(self.sample)
            x[key] = v
            with self.assertRaises(AssertionError):
                r.verify(x)
        x = deepcopy(self.sample)
        x["counts"][0]["clean"] = 2
        with self.assertRaises(AssertionError):
            r.verify(x)
        x = deepcopy(self.sample)
        x["delta"]["old"] = 1
        with self.assertRaises(AssertionError):
            r.verify(x)

    def test_transfer(self):
        for mode in ("native", "mirror"):
            for arm in ("main", "bare"):
                self.assertEqual(self.report[mode][arm]["new"]["actual"], 0)
        self.assertEqual(
            self.report["native"]["main"]["total"]["changed"]["options"], [20, 20, 67]
        )
        self.assertEqual(
            self.report["native"]["bare"]["total"]["paired"]["single"], [45, 61, 1014]
        )

    def test_structure_and_encoding(self):
        d = r.load(r.ROOT / "reduce43.json")
        self.assertEqual(d["mismatches"]["encoded"], 0)
        self.assertEqual(d["rows"], 4464)
        c = r.load(r.ROOT / "lens43.json")["results"]["0_0"]
        self.assertEqual(c["negate"]["vs_deployed"], [33, 56, 839])
        self.assertEqual(c["permute"]["vs_deployed"], [0, 0, 928])
        self.assertGreater(c["both"], 0)

    def test_prequential(self):
        x = r.load(r.HERE / "weights.json")["stages"]
        for a, b in zip(x, x[1:]):
            self.assertEqual(a["trained"] + a["new"], b["trained"])
            for key in ("gated", "prequential"):
                self.assertEqual(a["new"], sum(a[key]))
            self.assertIsNotNone(a["hypothesis"]["counterexample"])
        self.assertEqual(x[-1]["trained"], 4464)
