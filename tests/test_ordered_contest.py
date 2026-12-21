from importlib.util import find_spec
import unittest

if find_spec("ioh") and find_spec("z3"):
    from proofloop import ordered_contest as order, contest_minors as minors


@unittest.skipUnless(
    find_spec("ioh") and find_spec("z3"), "requires research dependencies"
)
class NewComparisons(unittest.TestCase):
    def test_preserve_order(self):
        w = order.expand_words((0, 1), 4)
        self.assertEqual(len(w), 16)
        self.assertEqual(sum(v.count(0) == 2 for v in w), 6)
        training = order.read(order.HERE / "training.json")
        self.assertGreater(len(training["True"]["failed"]), 0)
        c = training["True"]["examples"][0][-1]
        self.assertEqual(*map(sorted, c["schedules"]))
        self.assertNotEqual(*c["values"])

    def test_deletions(self):
        pool = minors.minor_pool(minors.VAR["chosen"])
        self.assertIn((), pool)
        self.assertEqual(minors.point((), [[1.0, -3.0]]), [0, 0])
        self.assertTrue(
            set(tuple(map(tuple, q)) for q in minors.VAR["chosen"]) <= set(pool)
        )

    def test_two_locks(self):
        self.assertEqual(order.seal2(), order.read(order.HERE / "sealed.json"))
        self.assertEqual(minors.seal(), order.read(order.HERE / "challenge_lock.json"))
