import unittest
from collections import Counter
from pathlib import Path
import json
from itertools import product

ROOT = Path(__file__).resolve().parents[1]


def read(p):
    return json.loads((ROOT / p).read_bytes())


class Options(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.v = read("proofloop/review37.json")

    def test_same_terminal(self):
        prior = self.v["history"]
        self.assertEqual(
            [prior[k] for k in ("total", "missing", "false", "time", "action")],
            [824, 55, 41, 81, 15],
        )
        g = self.v["all"]["grid"]
        self.assertEqual(g["total"] * 16, g["direct_calls"])
        self.assertEqual(
            g["adaptive_calls"],
            sum(g["choice" + str(i)] * d for i, d in enumerate((12, 16, 24, 28))),
        )
        self.assertEqual(len(self.v["mistakes"]), g["wrong"])
        self.assertFalse(self.v["exact_pass"])

    def test_matched_decisions(self):
        n = 0
        for tag in self.v["domain_order"]:
            for panel in read("proofloop/options/" + tag + ".json").values():
                for r in panel["records"]:
                    n += 1
                    self.assertEqual(r["arms"][r["pick"]], r["delta"]["v31"])
                    self.assertEqual(r["heads"]["main"], r["pick"])
                    self.assertEqual(r["pick"] // 5, r["heads"]["hidden"] // 5)
                    self.assertEqual(r["arms"][5], 0)
                    if tag in ("bits", "cuts"):
                        for i in [1, 6]:
                            self.assertEqual(r["arms"][i], r["arms"][i + 2])
        self.assertEqual(n, 3904)
        self.assertFalse(self.v["solver_pass"])

    def test_retention(self):
        checks = read("proofloop/options/checks.json")
        self.assertEqual(checks["eligible"], ["law4"])
        self.assertIn("now_pivot3", self.v["unstable"])
        for panel in self.v["acceptance"].values():
            for x in panel.values():
                self.assertEqual(x["keep"], sum(x["net"]) > 0)

    def test_horizons(self):
        for tag in [334, 336, 341]:
            levels = read(f"horizon10/shared{tag}.json")["levels"]
            self.assertEqual([s["one_shared"] for s in levels], [52, 52, 52, 57, 57])
            for s in levels:
                self.assertEqual(len(s["failures"]) + s["one_shared"], 57)
                self.assertEqual(len(s["witnesses"]) + s["original"], s["one_shared"])
