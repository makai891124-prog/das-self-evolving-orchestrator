import unittest
from combinatorics.extension import *


class TestTransport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.audit = json.loads((HERE / "extension.json").read_bytes())

    def test_search(self):
        first, second = mine()[:2]
        self.assertGreater(first[0], second[0])
        self.assertEqual(first[1], (1, -1, -1, 1))

    def test_relabel(self):
        a, b = self.audit["cycles"]
        self.assertNotEqual(sorted(a["lines"]), sorted(b["lines"]))
        for w in (a, b):
            group = [tuple(map(int, q)) for q in w["digits"]]
            for i in range(10):
                r = relation(*(normalize(q, i) for q in group), mine()[0])
                self.assertEqual(r["missing"], 0)
                self.assertEqual(len(r["active"]), w["rotations"][i])
            self.assertEqual(w["diagonal"], [12, 12])
        self.assertEqual([a["rotations"][i] for i in (0, 2)], [0, 2])

    def test_one(self):
        group = [tuple(map(int, q)) for q in self.audit["one"]["digits"]]
        r = relation(*group, mine()[0])
        self.assertEqual(r["active"], [51])
        self.assertEqual(r["score"], 98)
        with self.assertRaises(ValueError):
            relation(group[0], group[1], group[0], group[0], mine()[0])

    def test_boundaries(self):
        self.assertEqual(self.audit["summary"]["compatible"], 0)
        self.assertEqual(max(map(int, self.audit["trianglesByScore"])), 74)
        self.assertEqual(sum(self.audit["trianglesByScore"].values()), 9843)
