import unittest
from itertools import permutations, product
from combinatorics.symbol_cover import check, score, trades, Incomplete


class TestCover(unittest.TestCase):
    def test_against_exhaustive_order_four(self):
        n = 4
        q = tuple((i + j) % n for i in range(n) for j in range(n))
        trial = q, q, q
        rows = [[p for p in permutations(range(n)) if p[0] == k] for k in range(1, n)]
        available = set()
        for tail in product(*rows):
            z = q[:n] + sum(tail, ())
            if z != q and all(len(set(z[j::n])) == n for j in range(n)):
                available.add((z, q, q))
        self.assertTrue(available)
        for minimum in [-1, 0, 1, 4, 10]:
            expected = {r for r in available if score(r) - score(trial) >= minimum}
            self.assertEqual(set(trades(trial, 0, range(n), minimum)), expected)
        with self.assertRaises(Incomplete):
            list(trades(trial, 0, range(n), 0, limit=0))
        with self.assertRaises(ValueError):
            check((q, q, (0,) * 16))

    def test_other_border(self):
        q = tuple((2 - i + j) % 5 for i in range(5) for j in range(5))
        for x in trades((q, q, q), 2, [0, 1, 2, 3, 4], 1):
            self.assertEqual(x[2][:5], q[:5])
            self.assertEqual(x[2][::5], q[::5])
            self.assertEqual(x[:2], (q, q))
