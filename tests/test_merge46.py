"""Check both frozen studies with standard libraries, including corruptions."""

import unittest
from copy import deepcopy
from proofloop import review46 as a, retest46 as b, challenge46 as c, falsify46 as d


class TestMerge46(unittest.TestCase):
    def test_boundaries(self):
        self.assertEqual(a.bound(1 << 200, 0, 0, 1), 1)
        self.assertEqual(a.bound(1 << 256, 0, 0, 1), 0)
        self.assertEqual(a.bound(0, ((1 << 256) - 1) << 256, 256, 1), -1)
        self.assertEqual(a.bound(0, ((1 << 255) - 1) << 256, 256, 1), 0)
        self.assertEqual(a.bound(0, 1 << 1023, 1023, 5), -1)

    def test_reviews(self):
        for module, name in [
            (a, "review46"),
            (b, "retest46"),
            (c, "challenge46"),
            (d, "falsify46"),
        ]:
            data = module.run()
            self.assertEqual(data, a.load(a.ROOT / (name + ".json")))
            if module in (a, b):
                self.assertFalse(data["passed"])

    def test_corrupt(self):
        for module in (a, b):
            x = next(
                z["main"]
                for z in a.load(module.Q / "iris0.json")["0_0_0"]
                if z["main"]["root"]
            )
            module.check(x)
            for k, val in [
                ("win", "1"),
                ("loss", "f" * 257),
                ("calls", 2000),
                ("root", []),
            ]:
                bad = deepcopy(x)
                bad[k] = val
                with self.assertRaises(AssertionError):
                    module.check(bad)
            bad = deepcopy(x)
            bad["delta"]["old"] = 2
            with self.assertRaises(AssertionError):
                module.check(bad)
            if module is b:
                bad = deepcopy(x)
                bad["root"][39] = 0 if x["root"][39] > 16 else 99
                with self.assertRaises(AssertionError):
                    module.check(bad)

    def test_realized_value(self):
        t = a.load(a.ROOT / "review46.json")["native"]["main"]["total"]
        self.assertEqual(t["trace"][1], [113, 15, 576])
        self.assertEqual(t["trace"][-1], [38, 37, 629])
        self.assertEqual(t["new_wins"], 15)
        self.assertEqual(t["first"]["two"], [127, 101, 476])
        self.assertEqual(t["matrix"]["0,1"], 20)
        self.assertEqual(t["matrix"]["1,-1"], 3)
        self.assertEqual(t["matrix"]["0,-1"], 12)

    def test_identifiability(self):
        q = a.load(a.ROOT / "falsify46.json")["main0"]
        self.assertEqual(q["active"], 359)
        self.assertEqual(q["identical"] + q["same_loss_only"], 316)
        self.assertEqual(q["decisions"], [21, 22, 316])
        for kind, forced in (
            ("no_signal", 21),
            ("selected_bit", 21),
            ("score", 10),
            ("law_shape_score", 6),
            ("all", 0),
        ):
            self.assertEqual(q["distinctions"][kind]["min_mistakes"], forced)

    def test_sequence_of_rules(self):
        z = a.load(a.Q / "rules.json")
        self.assertEqual(len(z["history"]), 10)
        self.assertEqual(sum(k["cases"]["full"]["removed"] for k in z["history"]), 13)
        self.assertEqual(len(z["models"]["plain"]), 20)
        p = a.load(b.Q / "distinctions.json")
        self.assertEqual(len(p["search"]), 460)
        self.assertEqual(p["models"]["net"]["key"], ["bit", 39, 16])
        self.assertEqual(p["models"]["net"]["table"], {"1": "at0m1"})
        self.assertEqual(p["models"]["net"]["fallback"], "at3m1")

    def test_cross_machine(self):
        for mod in (a, b):
            data = a.load(mod.Q / "remote.json")
            self.assertEqual(len(data), 22)
            self.assertEqual(sum(map(len, data.values())), 84)
