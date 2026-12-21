import unittest
from combinatorics.border_orbit import symmetries, representative, apply_common
from combinatorics.symbol_cover import score


class Symmetries(unittest.TestCase):
    def test_commuting(self):
        n = 5
        square = lambda k: tuple((k * i + j) % n for i in range(n) for j in range(n))
        seed = tuple(map(square, (1, 2, 3)))
        p = symmetries(tuple(v[::n] for v in seed))
        self.assertEqual(len(p), 4)
        for perm in p:
            moved = apply_common(seed, perm)
            self.assertEqual(score(moved), score(seed))
            self.assertEqual(representative(moved), representative(seed))
            self.assertEqual([v[::n] for v in moved], [v[::n] for v in seed])

    def test_normalization(self):
        with self.assertRaises(ValueError):
            representative([[1, 0, 0, 1]] * 3)
