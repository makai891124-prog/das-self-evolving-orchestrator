import unittest
from importlib.util import find_spec

available = all(find_spec(k) for k in ("ioh", "z3"))
if available:
    from proofloop.contest.blind import *


@unittest.skipUnless(available, "IOH and earlier verifiers needed")
class Contest(unittest.TestCase):
    def test_extract(self):
        self.assertEqual(len(reachable([(1, 0, 2), (1, 1, 0)], 4)), 15)
        self.assertEqual(set(reachable([(1, 1)], 3)), {(0, 3), (1, 2), (2, 1), (3, 0)})
        self.assertEqual(DIAG["n"], 684)
        self.assertEqual(DIAG["independent_inputs"], 342)
        self.assertLess(DIAG["results"][str(tuple(DIAG["challenge"]))]["mean"], 0)

    def test_same_original(self):
        from proofloop.batch_option import run

        for off in (False, True):
            f = Black(2, 3, 6)
            design = choices(3, 2601331, off)
            for r in (False, True):
                z = run(f.problem, design, r, OLD[off])[0]
                self.assertEqual(solve("original", f, r, off, design)[0], z)
                q, e, n = evaluate(f, off, design, r)
                self.assertLessEqual(n, 4)
                self.assertTrue(all(v >= 0 for v in q.values()))

    def test_paid(self):
        t = Table((np.arange(64).reshape(32, 2), np.arange(32)), 1)
        for r in (False, True):
            evaluate(t, True, choices(2, 17, True), r)

    def test_shift(self):
        X = [[1, 2], [3, 4]]
        self.assertEqual(
            proposal([(0, 4), (1, 4)], X, True), proposal([(0, 4), (1, 4)], X, False)
        )
        self.assertNotEqual(proposal([(1, 4)], X, True), proposal([(1, 4)], X, False))

    def test_freeze(self):
        self.assertEqual(lock(), read(BASE / "lock.json"))
        book = read(BASE / "plans.json")
        self.assertEqual(book["False"]["evaluations"], book["True"]["evaluations"])
        self.assertEqual(book["False"]["evaluations"], 342 * 64)
