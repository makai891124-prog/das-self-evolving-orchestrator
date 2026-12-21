import unittest
from itertools import product
from combinatorics.joint import best_triple
from combinatorics.symbol_cover import score, trades


class JointTest(unittest.TestCase):
    def test_three_way_against_cartesian_product(self):
        q = tuple((a + b) % 4 for a in range(4) for b in range(4))
        base = q, q, q
        options = [q] + [r[0] for r in trades(base, 0, range(4), -50)]
        self.assertGreater(len(options), 1)
        for pools in [
            (options, options, options),
            (options, [q], options[:2]),
            ([q], options[:-1], options),
        ]:
            truth = [score(x) for x in product(*pools)]
            got = best_triple(base, pools)
            self.assertEqual(got["best"], max(truth))
            self.assertEqual(score(got["choices"]), max(truth))
            self.assertEqual(got["count"], truth.count(max(truth)))

    def test_guards_and_duplicates(self):
        q = (0, 1, 1, 0)
        self.assertRaises(ValueError, best_triple, (q, q, q), [[], [], [(1, 0, 0, 1)]])
        self.assertEqual(best_triple((q, q, q), [[q, q], [], []])["count"], 1)
