import unittest
from importlib.util import find_spec

if find_spec("z3"):
    from proofloop.relations.blind import *


@unittest.skipUnless(find_spec("z3"), "requires z3")
class InteractionTest(unittest.TestCase):
    def test_subsets(self):
        edits = [(1, 2), (2, 8), (3, 8)]
        z = change(BASE, edits)
        box = set(lattice(BASE, [edits]))
        self.assertEqual(len(box), 8)
        self.assertEqual(minimal(BASE, box, {z}), [z])
        self.assertFalse(minimal(BASE, box - {BASE}, {z}))
        w = change(BASE, edits[:1])
        self.assertEqual(minimal(BASE, box, {z, w}), [w])
        with self.assertRaises(ValueError):
            designs("[[[8,999]]]")

    def test_recognition(self):
        doc = read(ROOT / "experiments.json")
        self.assertEqual(sorted(doc["history"].values()), [18, 72])
        self.assertEqual(len(doc["anchors"]), 6)
        self.assertTrue(doc["outsideMoved"])
        self.assertTrue(doc["irreducible"]["3"])
        self.assertEqual(read(ROOT / "lock.json"), freeze())

    def test_holdout(self):
        policy = read(ROOT / "order.json")
        v = list(map(tuple, policy["withheld"][0]))
        self.assertFalse(set(v).intersection(history()[1]))
        self.assertEqual(len(set(v)), 384)
        self.assertTrue(all(map(unknown, v)))
        self.assertTrue(all(0 <= risk(policy["trees"]["learned"], w) <= 1 for w in v))

    def test_refutation(self):
        z = change(BASE, [(2, 1), (3, 1)])
        self.assertEqual(emission(BASE, 0)[0], 0)
        self.assertEqual(emission(z, 0)[0], 1)
        self.assertTrue(
            all(emission(change(BASE, [(i, 1)]), 0)[0] == 0 for i in (2, 3))
        )
        case = score({z: 0}, {z: (0, -3)})
        self.assertEqual(case["overturned"], 1)
