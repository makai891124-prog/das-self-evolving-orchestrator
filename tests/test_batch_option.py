import unittest
from importlib.util import find_spec

if find_spec("z3"):
    from proofloop.hidden_option import *


@unittest.skipUnless(find_spec("z3"), "requires historical dependencies")
class TestBatches(unittest.TestCase):
    def test_seal(self):
        self.assertEqual(lock(), read(DIR / "lock.json"))
        self.assertEqual(seal_hidden(), read(DIR / "hidden_lock.json"))

    def test_all_plans(self):
        for n in range(1, 7):
            acts = plans(n)
            self.assertEqual(len(acts), n * (n + 3) // 2)
            self.assertEqual(
                set(acts),
                {(a, b) for a, b in product(range(n + 1), repeat=2) if 1 <= a + b <= n},
            )

    def test_endogenous_length(self):
        # Information first pays after 2 calls. Commit all at once when the
        # outcomes agree. Both tests share the same available actions.
        def case(high):
            x = [0, 0] + [high] * 5
            y = [0] * 7
            cost = [
                [int(i != 6 if high else j != 4) for j in range(7)] for i in range(7)
            ]
            return ((1, 2, 1), False, (0,) * 5, x, y, cost)

        def root(data):
            p = fit(data, (5,))
            return lookup(p, 0, 0, features((0,) * 5, [0], [0]))

        self.assertEqual(root([case(0), case(1)]), (2, 0))
        self.assertEqual(root([case(1)]), (6, 0))
