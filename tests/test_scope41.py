"""Replay the public ledgers with no numerical training dependencies."""

import unittest
from proofloop import review41 as study
from proofloop.challenge41 import stress


class Scope41Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.review = study.review41()

    def test_remote(self):
        self.assertEqual(self.review, study.load(study.ROOT / "review41.json"))
        self.assertEqual(self.review["native"]["all"]["calls"], 340 * 234)
        self.assertEqual(self.review["mirror"]["all"]["calls"], 244 * 234)

    def test_corruption(self):
        row = study.load(study.LAB / "bits0.json")["0_0_0"][0]
        for field in ("calls", "changed", "switches"):
            with self.subTest(field=field), self.assertRaises(AssertionError):
                study.check41({**row, field: row[field] + 1})
        with self.assertRaises(AssertionError):
            study.check41(dict(row, moves=[7] + row["moves"][1:]))

    def test_fixed_and_changed_tapes(self):
        x = self.review["replay"]
        self.assertEqual(
            [x["first"][k] for k in ("beat", "tie", "lose")], [166, 29, 157]
        )
        self.assertEqual(x["first"]["lose_other_tape_wins"], 92)
        ids = set()
        for case in x["conflicts"]:
            ids.add(tuple(case["idx"]))
            a, b = case["first"], case["alternate"]
            self.assertTrue(1 in a and 1 in b)
            self.assertFalse(any(u == v == 1 for u, v in zip(a, b)))
        self.assertEqual(len(ids), 52)

    def test_scope_obstructions(self):
        from proofloop.challenge41 import conflicts, obstruction

        self.assertEqual(obstruction([{0, 1}, {1, 2}, {0, 2}]), [0, 1, 2])
        self.assertEqual(obstruction([{0}, set(), {0, 2}]), [])
        data = conflicts()
        self.assertEqual(data, study.load(study.ROOT / "limits41.json"))
        self.assertEqual(
            data["tally"], dict(common=205, core2=66, core3=2, all_empty=79)
        )

    def test_eligibility(self):
        self.assertFalse(self.review["solver_pass"])
        self.assertTrue(self.review["evidence_pass"])
        self.assertEqual(
            [k for k, v in self.review["tests"].items() if not v], ["domains"]
        )
        d = self.review["native"]["all"]
        self.assertEqual(d["failures"]["lose"]["recover"], [48, 135, 7])
        self.assertEqual(d["failures"]["beat"]["recover"], [119, 74, 13])
        self.assertEqual(d["paired"]["simple"], [460, 333, 567])

    def test_omissions(self):
        study2 = study.load(study.ROOT / "challenge41.json")
        result = stress(self.review)
        self.assertEqual(study2["omission"], result)
        for name, n in (("native", -20), ("mirror", -35)):
            m = result[name]["simple"]
            self.assertIn("digits", m["flips"])
            self.assertEqual(sum(m["omit"]["digits"]["net"]), n)
            record = study2["forecast"][name]
            self.assertEqual(
                record["all"],
                study.count(v for a in record["paired"].values() for v in a),
            )
        for key, trace in study2["traces"].items():
            if key.startswith("extension"):
                self.assertLess(trace["selected"], trace["local"])
                self.assertLess(trace["local"], min(trace["fixed"]))

    def test_proposal_ablation(self):
        w = study.load(study.LAB / "weights.json")
        self.assertEqual(len(w["full"]), 4)
        self.assertEqual(w["full"], w["base"])
        g = study.load(study.LAB / "guard.json")
        self.assertEqual(g["choice"], "stable")
        self.assertEqual(g["reversed"], [5, 8])

    def test_frontier(self):
        for t in (334, 336, 341):
            p = study.ROOT.parent / "horizon10"
            data = study.load(p / f"exchange{t}.json")
            roots = study.load(p / f"verify41_{t}.json")
            for k, d in ((3, 3), (4, 2)):
                group = [x for x in data if x["slots_limit"] == k]
                self.assertEqual([x["d"] for x in group], list(range(1, d + 1)))
                self.assertTrue(all(x.get("unsat") for x in group[:-1]))
                self.assertEqual(len(set(group[-1]["slots"])), k)
                self.assertEqual(len(roots[f"{k}_{d}"]), 57)
                self.assertGreater(roots[f"{k}_{d-1}"]["nodes"], 0)
