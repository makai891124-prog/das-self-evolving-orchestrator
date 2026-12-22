"""Independent assertions and negative controls for both freezes."""

import unittest
from copy import deepcopy
from fractions import Fraction
from proofloop import review45 as a, retest45 as b, assignment45 as c


class TestRestoration(unittest.TestCase):
    def test_timing(self):
        self.assertEqual(
            (a.MONO.bit_count(), a.FIXED.bit_count(), b.INTERVAL.bit_count()),
            (36, 4, 45),
        )
        self.assertEqual(a.close((2, 0, 1, 2, 0)), (2, 2, 3, 3, 3))
        self.assertEqual(a.blocked(1 << 512, 0), 1)
        self.assertEqual(a.blocked(1 << 1, 0), 5)
        self.assertEqual(a.blocked(1 << 1, 1), 6)
        self.assertEqual(a.blocked(0, 0), 0)

    def test_old_diagnosis(self):
        x = a.load(a.ROOT / "barrier45.json")["summary"]["prior31"]
        self.assertEqual(
            [
                x[k]
                for k in (
                    "n",
                    "required_with_original_laws",
                    "forced",
                    "must_drop_best",
                )
            ],
            [31, 23, 19, 11],
        )
        for t in a.load(a.ROOT / "ordinal45.json").values():
            for arm in ("main", "bare"):
                self.assertEqual(t["all"][arm]["trinary_mismatch"], 0)

    def test_frozen(self):
        for r, file in [(a, "review45"), (b, "retest45"), (c, "assignment45")]:
            x = r.run()
            self.assertEqual(x, a.load(a.ROOT / (file + ".json")))
            if r != c:
                self.assertFalse(x["passed"])

    def test_detect_conflicts(self):
        for study in (a, b):
            x = a.load(study.Q / "bits0.json")["0_0_0"][0]["main"]
            study.check(x)
            for k, v in [("win", "1"), ("n", 49), ("loss", "f" * 257)]:
                bad = deepcopy(x)
                bad[k] = v
                with self.assertRaises(AssertionError):
                    study.check(bad)
            bad = deepcopy(x)
            bad["delta"]["old"] = 2
            with self.assertRaises(AssertionError):
                study.check(bad)

    def test_counterexamples(self):
        x = a.run()["native"]["main"]["total"]
        self.assertEqual(x["need_return"], [33, 0])
        self.assertEqual(x["blocked_need"], [22, 5, 2, 3, 1])
        self.assertEqual(x["restore_dual"], 1)
        y = b.run()["native"]["main"]["total"]
        self.assertEqual(y["need_return"], [28, 0])
        self.assertEqual(y["restricted"], 19)
        self.assertEqual(y["captured"]["rare"], 11)
        self.assertEqual(y["relative"]["rare"], [25, 121, 334])
        self.assertEqual(y["restore_dual"], 0)

    def test_shuffle(self):
        d = a.load(a.ROOT / "assignment45.json")["v45b"]["main0"]["rare"][0]
        self.assertEqual(Fraction(d["expected"]["needed"]), Fraction(271, 33))
        self.assertEqual(d["observed"]["needed"], 11)
        x = dict(law=0, r=[-1], win="2", loss="0", codes={"full": 1})
        pairs = [
            ("task", "0_0_0", x),
            ("task", "0_0_0", dict(x, codes={"full": 0}, win="0", loss="2")),
        ]
        self.assertEqual(c.profile(pairs, "full", False)["difference"]["net"], 1)
        self.assertEqual(c.profile(pairs, "full", True)["difference"]["net"], 0)
