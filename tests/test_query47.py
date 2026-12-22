"""Verify two precommitments, a matched null and the counterexample boundary."""

import unittest
from copy import deepcopy
from proofloop import (
    review47 as a,
    retest47 as b,
    exchange47 as e,
    credit47 as c,
    reduce47 as r,
)


class TestQuery47(unittest.TestCase):
    def test_reviews(self):
        for m in (a, b, e, c):
            result = m.run()
            self.assertEqual(
                result, a.load(a.ROOT / (m.__name__.split(".")[-1] + ".json"))
            )
            if m in (a, b):
                self.assertFalse(result["passed"])
                self.assertFalse(result["native"]["main"]["evidence"])

    def test_reject_corruption(self):
        for m, key in ((a, "x"), (b, "sig")):
            z = next(
                t["main"] for t in a.load(m.Q / "iris0.json")["0_0_0"] if t["main"][key]
            )
            m.check(z)
            for field, val in (("calls", 23), ("win", hex(1 << 900)), ("prefix", 0)):
                x = deepcopy(z)
                x[field] = val
                with self.assertRaises(AssertionError):
                    m.check(x)
            x = deepcopy(z)
            x["delta"]["old"] = 3
            with self.assertRaises(AssertionError):
                m.check(x)
            x = deepcopy(z)
            if m == a:
                x["id"]["real"] = 29
            else:
                x["shadow_cost"] = 55
            with self.assertRaises(AssertionError):
                m.check(x)

    def test_comparison_boundary(self):
        unit = 0.75e-9
        xs = [
            r.history(2 * unit, [0, 0, 3 * unit, 3 * unit], i * unit, r.EPS)
            for i in (0, 1)
        ]
        self.assertEqual(xs[0][0][:3], xs[1][0][:3])
        self.assertEqual([v for _, v in xs], [3, 2])
        for i in (0, 1):
            _, s = xs[i]
            self.assertEqual(
                r.memoized_action(
                    i * unit, [0, 3 * unit, 3 * unit, 2 * unit, 2 * unit], r.EPS
                ),
                s > 2,
            )

    def test_exact_null(self):
        z = a.load(a.ROOT / "exchange47.json")["primary"]
        self.assertEqual(
            (z["arrangements"], z["variable_strata"], z["tail"]), (9216, 1, "1/2")
        )

    def test_common_prefix(self):
        d = a.load(a.ROOT / "credit47.json")
        self.assertEqual(len(d["first_trial_losses"]), 2)
        for arm in a.ARMS:
            for flip in "01":
                rec = d[arm + flip]
                for z in rec["batches"] + [rec["total"]]:
                    self.assertEqual(
                        z["total"][:2], [z["early"][i] + z["late"][i] for i in (0, 1)]
                    )
                    self.assertEqual(
                        z["opportunities"],
                        [x + y for x, y in zip(z["late"], z["declined"])],
                    )
