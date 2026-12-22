"""Regression, mutation and blind counterfactual checks."""

import unittest
from copy import deepcopy
from proofloop.recall44 import archived
from proofloop import (
    review49 as first,
    retest49 as second,
    ceiling49,
    confirm49 as last,
)


class Future49(unittest.TestCase):
    def test_rebuild(self):
        for m, name in (
            (first, "review49"),
            (second, "retest49"),
            (ceiling49, "ceiling49"),
            (last, "reopen49"),
        ):
            value = m.run()
            self.assertEqual(value, first.read(first.ROOT / (name + ".json")))
            if m is not ceiling49:
                self.assertFalse(value["passed"])

    def test_alias_and_creation(self):
        log = first.read(first.Q / "repairs.json")
        self.assertEqual(sum(z["n"] for z in log), 16128)
        self.assertEqual(log[-1]["old_alias"], 16128)
        self.assertLess(log[-1]["attack"]["alias"], 16128)
        y = first.read(first.ROOT / "review49.json")["native"]["main"]["total"]
        self.assertEqual((y["proposed"], y["effective"], y["capacity"]), (2, 0, 324))

    def test_useful_does_not_imply_winning(self):
        k = first.read(first.ROOT / "retest49.json")["native"]["main"]
        self.assertEqual(k["total"]["versus"]["reverse"], [34, 6, 632])
        self.assertEqual(k["total"]["versus"]["zero"], [4, 2, 666])
        c = first.read(first.ROOT / "ceiling49.json")["0main"]["full"]
        self.assertEqual(c["against_read"]["perfect"], [27, 45, 600])
        self.assertEqual(c["blocked"], 45)
        self.assertEqual(
            k["additional"]["open_pair"], dict(create=14, lost=15, keep=20, absent=623)
        )

    def test_witness_and_swaps(self):
        z = next(
            item["main"]
            for rs in first.read(second.h.HOME / "iris0.json").values()
            for item in rs
            if len(set(j[1] for j in item["main"]["order"][:4])) >= 3
        )
        second.score(z)
        for key in ["calls", "order", "moves", "actual"]:
            d = deepcopy(z)
            if key == "calls":
                d[key] += 1
            elif key == "order":
                d[key][0][1] = d[key][0][0]
            else:
                d[key][0] = -1
            with self.assertRaises(AssertionError):
                second.score(d)
        changed = deepcopy(z)
        changed["obs"][0] = [0] * 7
        changed["scores"] = [99] * 128
        self.assertEqual(
            second.h.define(z, [0, 1, 2]), second.h.define(changed, [0, 1, 2])
        )

    def test_new_route(self):
        item = first.read(last.t.ROOT / "bits0.json")["0_0_0"][0]["main"]
        last.score(item)
        copy = deepcopy(item)
        copy["scores"] = list(reversed(copy["scores"]))
        self.assertEqual(last.t.features(item), last.t.features(copy))
        copy = deepcopy(item)
        copy["actual"][0] ^= 1
        with self.assertRaises(AssertionError):
            last.score(copy)
        self.assertFalse(first.read(first.ROOT / "reopen49.json")["incremental"])

    def test_finite_boundaries(self):
        d = first.read(first.ROOT.parent / "horizon10/value49.json")["summary"]
        self.assertEqual(d["centers"]["both"], 384)
        self.assertEqual(d["queries"]["flip"], 292)
        self.assertLess(max(map(int, d["joint"])), 100)
        curve = d["examples"]["reversal"]["curve"]
        self.assertEqual(curve[7], [280, 480, 456])
        self.assertEqual(curve[8], [320, 500, 504])
