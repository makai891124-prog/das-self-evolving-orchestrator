import unittest
from importlib.util import find_spec

if find_spec("z3"):
    from proofloop.effects.blind import *


@unittest.skipUnless(find_spec("z3"), "requires symbolic verifier dependency")
class EffectTest(unittest.TestCase):
    def test_disjoint_states(self):
        s = panels()
        self.assertEqual(len({v for P in s for pair in P for v in pair}), 3072)
        for P in s:
            self.assertEqual(sum(a[8] == b[8] for a, b in P), 128)
            self.assertTrue(all(emission(a, 0)[0] == emission(b, 0)[0] for a, b in P))

    def test_record(self):
        doc = read(HOME / "history.json")
        self.assertEqual(sum(doc["groups"].values()), 41)
        self.assertEqual(doc["streams"], {"(1, 0, 1, 0, 0)": 70})
        self.assertEqual(doc["states"], 15)
        self.assertEqual(seal(), read(HOME / "lock.json"))

    def test_perturbation(self):
        diag = read(HOME / "switch.json")
        for v in diag.values():
            self.assertEqual(v["winner"], 12)
            self.assertEqual(v["disabled"], [1])
            self.assertEqual(v["unresolved"], [])
        plan = read(HOME / "isolated.json")
        self.assertTrue(all(z[3] == 0 for d in plan["docs"] for b in d for z in b))
        a, b = panels()[0][0]
        route = events(plan["docs"][0])
        self.assertEqual(truth((a, a), route), (0,) * 6)
        x = truth((a, b), route)
        self.assertEqual(x[5], -truth((b, a), route)[5])
        self.assertEqual(
            x[1], truth((a, change(b, [(5, 1 - b[5]), (7, 1 - b[7])])), route)[1]
        )

    def test_proposals(self):
        with self.assertRaises(ValueError):
            plan_text("[0,0,0,0,0,0,0,99]")
        with self.assertRaises(ValueError):
            interpret("def judge(d): return 256", 8)
