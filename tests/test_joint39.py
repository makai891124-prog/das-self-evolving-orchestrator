"""Regression checks on the frozen protocol. No external libraries needed."""

import unittest
from copy import deepcopy
from proofloop.review39 import ROOT, STUDY, load, review, summarize


class TestJointActions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = review()

    def test_full_replay(self):
        self.assertEqual(load(ROOT / "review39.json"), self.data)
        for name, n in [("native", 1232), ("mirror", 848)]:
            group = self.data[name]["overall"]
            self.assertEqual(group["n"], n)
            self.assertEqual(group["calls"], 234 * n // 4)
            self.assertEqual(sum(group["picks"].values()), n)
            self.assertEqual(
                sum(group["next"]["information"]), group["menu"]["opportunity"]
            )
            self.assertEqual(
                group["cost"]["improved"],
                group["cost"]["direct"] + group["cost"]["random"],
            )
            for score in group["paired"].values():
                self.assertEqual(sum(score), n)

    def test_no_promotion(self):
        self.assertTrue(self.data["route_pass"])
        self.assertFalse(self.data["solver_pass"])
        self.assertEqual([k for k, v in self.data["gates"].items() if not v], ["local"])
        panel = self.data["native"]["overall"]
        self.assertEqual(panel["paired"]["v37"], [567, 119, 546])
        self.assertEqual(panel["paired"]["local"], [224, 559, 449])
        self.assertEqual(panel["menu"]["joint"], 41)
        self.assertGreater(panel["menu"]["removed"], panel["menu"]["new_points"])
        self.assertEqual(self.data["mirror"]["overall"]["menu"]["joint"], 6)

    def test_corrupt_records(self):
        panel = load(STUDY / "bits0.json")["0_0_0"]
        idx = next(i for i, d in enumerate(panel) if d["next"].get("joint"))
        for field, name, value in [
            ("cost", "extra", 55),
            ("next", "information", 0),
            ("next", "random_first", 1),
        ]:
            bad = deepcopy(panel)
            bad[idx][field][name] = value
            with self.assertRaises(AssertionError):
                summarize(bad)

    def test_learning_and_intervention(self):
        checkpoints = load(STUDY / "router.json")
        self.assertEqual([s["stats"]["n"] for s in checkpoints], [148] * 4)
        self.assertEqual([s["updates"] for s in checkpoints], [169, 330, 471, 637])
        self.assertEqual(len(load(STUDY / "space.json")["moves"]), 2)
        self.assertEqual(len(load(STUDY / "space.json")["sensors"]), 5)
        for step in range(4):
            self.assertEqual(sum(self.data["native"]["overall"]["stages"][step]), 1232)

    def test_binary_equivalence(self):
        d = load(ROOT / "binary39.json")
        self.assertEqual((len(d["labels"]), len(d["classes"])), (35, 16))
        self.assertEqual(d["ancestor"], d["deployed"][0])
        self.assertEqual(set(d["blocked"]), {"++-", "+++"})
        for i in d["deployed"]:
            for k in d["blocked"]:
                self.assertEqual(d["classes"][i][k]["positive"], 2001)

    def test_envelope_and_examples(self):
        d = load(ROOT / "witness39.json")
        self.assertEqual(d["totals"]["0"]["fixed_local"], [349, 447, 436])
        self.assertEqual(d["totals"]["1"]["fixed_local"], [251, 387, 210])
        for tag, report in d["domains"].items():
            good = report["witnesses"]["joint_" + tag]
            bad = report["witnesses"]["lost_future_" + tag]
            self.assertLess(good["sample"], good["before"])
            self.assertLess(good["next"][2], min(good["next"][:2]))
            self.assertGreater(bad["next"][2], bad["next"][0])
            for row in report["results"].values():
                self.assertGreaterEqual(row["four"][0], row["same_timing"][0])
                self.assertLessEqual(row["four"][1], row["same_timing"][1])

    def test_trust_limits(self):
        for panel in ("334", "336", "341"):
            d = load(ROOT.parent / "horizon10" / ("mixed" + panel + ".json"))
            self.assertEqual(len(set(d["candidates"])), 9)
            self.assertEqual(
                [(r["trusted"], r["depth"]) for r in d["results"]], [(1, 6), (2, 5)]
            )
            self.assertEqual(len(d["results"][1]["policy"]), 57)
            for r in d["results"]:
                self.assertEqual(
                    sorted(t for h, t, i, _ in r["excluded"] if h == r["depth"] - 1),
                    sorted(d["candidates"]),
                )
