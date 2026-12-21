import unittest
from importlib.util import find_spec

if find_spec("z3"):
    from proofloop.decision.blind import *


@unittest.skipUnless(find_spec("z3"), "requires symbolic dependency")
class Direction(unittest.TestCase):
    def test_new(self):
        self.assertEqual(read(HERE / "lock.json"), seal2())
        self.assertEqual(
            len({v for g in panels() + extra() for p in g for v in p}), 4096
        )

    def test_refutation(self):
        data = read(HERE / "repair.json")
        for d in data.values():
            for item in d["rules"]:
                x = item["first"]
                rev = tuple(-i for i in x)
                self.assertNotEqual(
                    apply(item["src"], tuple(x)), -apply(item["src"], rev)
                )
                self.assertEqual(
                    coded(item["src"], tuple(x), item["coef"]),
                    -coded(item["src"], rev, item["coef"]),
                )

    def test_involution(self):
        D = [3, -3, 4, 0]
        Y = [9, 1, -8, 1000]
        d = fit_(D, Y)
        self.assertEqual(actions(D, d), [1, -1, -1, 0])
        self.assertEqual(actions([-x for x in D], d), [-1, 1, 1, 0])
