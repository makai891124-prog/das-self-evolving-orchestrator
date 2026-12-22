"""Independent tests on frozen outcomes, provenance and tampering."""

import unittest
from copy import deepcopy
from proofloop import review48 as a, retest48 as b, calibration48 as c
from horizon10 import channel48


class Effect48(unittest.TestCase):
    def test_records(self):
        for mod, name in ((a, "review48"), (b, "retest48"), (c, "calibration48")):
            result = mod.run()
            self.assertEqual(result, a.load(a.ROOT / (name + ".json")))
            if mod is not c:
                self.assertFalse(result["passed"])

    def test_prior_successes_and_losses(self):
        x = a.load(a.ROOT / "review48.json")["native"]["main"]["total"]
        self.assertEqual(x["events"]["real"]["taken"], [7, 9, 24])
        self.assertEqual(x["paired"]["previous"][:2], [9, 9])
        self.assertEqual(x["events"]["previous"]["taken"], [2, 4, 6])
        self.assertEqual(x["n_forks"], sum(x["potential"]))

    def test_tamper(self):
        for mod in (a, b):
            z = next(
                s["main"]
                for rows in a.load(mod.Q / "iris0.json").values()
                for s in rows
                if s["main"]["reached"]
            )
            mod.check(z)
            for field, v in (("calls", 1), ("early", True), ("reached", False)):
                r = deepcopy(z)
                r[field] = v
                with self.assertRaises(AssertionError):
                    mod.check(r)
            r = deepcopy(z)
            r["rel"][2][4] = 2
            with self.assertRaises(AssertionError):
                mod.check(r)
            r = deepcopy(z)
            r["s"][134] = 0 if z["id"]["real"] else 17
            with self.assertRaises(AssertionError):
                mod.check(r)
            if mod is b:
                r = deepcopy(z)
                r["chosen"]["forceLreverse"] = 3
                with self.assertRaises(AssertionError):
                    mod.check(r)

    def test_contingency(self):
        d = a.load(a.ROOT / "retest48.json")["native"]
        self.assertTrue(all(z["forceL"]["positive"] for z in d["main"]["batches"]))
        self.assertFalse(any(z["forceL"]["positive"] for z in d["cut"]["batches"]))
        self.assertFalse(d["main"]["evidence"])

    def test_not_a_solution(self):
        docs = a.load(a.ROOT.parent / "horizon10/border48.json")
        for name, tables in docs["witnesses"].items():
            self.assertEqual([x[::10] for x in tables], list(channel48.FIRST))
            self.assertEqual(
                sum(
                    len(set(zip(tables[i], tables[j])))
                    for i, j in [(0, 1), (0, 2), (1, 2)]
                ),
                int(name),
            )
            with self.assertRaises(AssertionError):
                channel48.validate(tables)
