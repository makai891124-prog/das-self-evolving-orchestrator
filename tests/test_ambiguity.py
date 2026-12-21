import unittest
from importlib.util import find_spec
from itertools import product

if find_spec("z3"):
    from proofloop.ambiguity import local_changes, regret_floor, swap


@unittest.skipUnless(find_spec("z3"), "requires symbolic dependency")
class Ambiguity(unittest.TestCase):
    def test_optimum(self):
        for r in product(range(-2, 3), repeat=5):
            perfect = sum(max(0, z) for z in r)
            for choice in (0, 1):
                self.assertLessEqual(regret_floor(r), perfect - choice * sum(r))
            self.assertEqual(regret_floor(r), min(perfect, perfect - sum(r)))
            self.assertEqual(regret_floor(r) > 0, min(r) < 0 < max(r))

    def test_partition(self):
        seq = [(0, "a"), (0, "b"), (1, "b"), (1, "c")]
        for cross, count in ((False, 2), (True, 3)):
            tests = list(local_changes(seq, cross))
            self.assertEqual(len(tests), count)
            for i, j, alt in tests:
                self.assertEqual(seq[:i], alt[:i])
                self.assertEqual(cross, seq[i][0] != seq[j][0])
                self.assertEqual(swap(alt, i, j), seq)
                self.assertEqual([x[0] for x in seq], [x[0] for x in alt])
                self.assertCountEqual([x[1] for x in seq], [x[1] for x in alt])
