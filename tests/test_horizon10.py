import unittest
from horizon10.certificate import *


class TestTen(unittest.TestCase):
    def test_control(self):
        r = read_bound()
        self.assertEqual(r["reference"]["defects"], {"9": 1})
        self.assertEqual(r["total"], sum(r["deficit"].values()))
        self.assertEqual(
            r["total"], sum(x * y for x, y in combinations(r["dimensions"], 2))
        )
        self.assertEqual(r["copies"], 91)
        self.assertTrue(all(not z["defects"] for z in r["freed"]))
        self.assertEqual(
            sum(v for k, v in r["deficit"].items() if int(k) <= 8),
            sum(r["profile"].values()),
        )

    def test_witness(self):
        r = json.loads((HERE / "counts.json").read_bytes())
        self.assertEqual(sum(r["capacity"].values()), 305)
        self.assertEqual(r["capacity"]["7"], 1)
        for h, rows in [(0, r["control"])] + [(4, q) for q in r["other"]]:
            for p, c, need, n, mult in rows:
                self.assertLess(n, need)
                self.assertLess(8 - h + c * n, (c + 1) * (10 - p))
                self.assertGreater(mult, 0)
        self.assertEqual(max(r["compatible"]), 65)

    def test_cheap(self):
        q = tuple((i + j) % 10 for i in ID for j in ID)
        self.assertEqual(len(list(near(q, q, ALL, 0, 0, 0))), 0)
        self.assertEqual(max(map(len, packing([1, 2, 3, 12]))), 3)
        self.assertTrue(all(check([p] * 3) == 10 for p in bundles(q)))
