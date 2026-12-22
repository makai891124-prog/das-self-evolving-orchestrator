import unittest
from copy import deepcopy
from proofloop.review40 import HERE, ROOT, review40, load, checkrow
from proofloop.split40 import stratify


class TestLearnedMoves(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = review40()

    def test_interpreter_receipts(self):
        self.assertEqual(load(HERE / "gaps.json")["impossible_in_entire_bank"], ["+++"])
        self.assertEqual(load(HERE / "gaps.json")["clauses"], ["++*"])
        self.assertEqual(
            sum(
                len(load(HERE / (x + ".json")))
                for x in ("advice", "sources", "second", "index", "recurrence")
            ),
            40,
        )
        self.assertEqual(load(HERE / "selection.json")["stress"]["pairs"], 28)
        d = load(HERE / "disproof.json")
        self.assertEqual(set(d["bits"]), {"4_7"})
        self.assertEqual(set(d["bbob"]), {"4_7", "5_6"})

    def test_ledger(self):
        self.assertEqual(self.result, load(ROOT / "review40.json"))
        self.assertFalse(self.result["solver_pass"])
        self.assertTrue(self.result["route_pass"])
        self.assertEqual(
            [k for k, x in self.result["tests"].items() if not x], ["no_domain_loss"]
        )
        self.assertEqual(
            self.result["native"]["overall"]["upper"]["oracle"], [676, 157, 399]
        )
        self.assertEqual(
            self.result["native"]["overall"]["pairs"]["local"], [449, 352, 431]
        )
        for name, n in [("native", 1232), ("mirror", 848)]:
            x = self.result[name]["overall"]
            self.assertEqual(x["n"], n)
            self.assertEqual(x["calls"], n // 4 * 234)
            self.assertEqual(sum(x["picks"].values()), n)
            self.assertEqual(x["cost"]["prefix"] + x["cost"]["calls"], n * 54)
            for v in x["pairs"].values():
                self.assertEqual(sum(v), n)

    def test_negative_controls(self):
        row = next(
            r for r in load(HERE / "iris1.json")["1_0_0"] if r["next"].get("wide")
        )
        for key, field, value in [
            ("next", "gain", 0),
            ("cost", "fallback", 55),
            ("next", "rank", -1),
            ("next", "after", 99),
            ("next", "local", 0),
        ]:
            bad = deepcopy(row)
            bad[key][field] = value
            with self.assertRaises(AssertionError):
                checkrow(bad, 7)

    def test_no_witness_inflation(self):
        d = stratify(0)
        self.assertEqual(d, load(ROOT / "split40.json")["native"])
        self.assertEqual(d["distinct_wide"], 1)
        self.assertEqual(len(d["wide"]), 2)
        self.assertEqual(d["pairs"]["simple"], [124, 193, 915])
        case = load(ROOT / "trace40.json")["iris_0_wide"]
        self.assertEqual(case["loss"], [87, 86, 85, 85, 84])
        self.assertEqual(case["best_one_flip"], 85)
        self.assertIsNone(case["opportunity"]["optimal"][0]["bought"])
        self.assertEqual(case["opportunity"]["deployed_next"], 85)

    def test_late_outage(self):
        h = ROOT.parent / "horizon10"
        for t in ("334", "336", "341"):
            a = load(h / ("outage" + t + ".json"))
            self.assertEqual([len(r["success"]) for r in a["panels"]], [36, 0, 0, 0, 3])
            self.assertEqual(
                [len(r["early"]) for r in load(h / "timing40.json")[t]], [1, 3]
            )
            cover = load(h / "insurance40.json")[t]
            self.assertEqual(len(cover["covered"]), 57)
            self.assertTrue(all(len(g) >= 2 for g in cover["covered"].values()))
            self.assertEqual(len(cover["example"]), 5)

    def test_four_rounds(self):
        snapshots = load(HERE / "router.json")
        self.assertEqual([s["stats"]["n"] for s in snapshots], [154] * 4)
        self.assertEqual([s["updates"] for s in snapshots], [546, 1048, 1860, 2559])
