import unittest
from proofloop import contrast as loop


class RepairTests(unittest.TestCase):
    def test_corrupt_statement(self):
        with self.assertRaises(ValueError):
            loop.bind(dict(id=loop.TARGET, statement_sha256=loop.SHA,
                           statement="changed"))

    def test_learn_without_target(self):
        primes = loop.sieve(2**21 + 96)
        rows = [c for n in loop.TRAIN for c in loop.cases(n, primes)]
        for seed in ["ijr", "ijr0", "ij0", "r0", ""]:
            with self.subTest(seed=seed):
                final, edits, size = loop.learn(seed, rows, primes)
                self.assertEqual(final, "ijr")
                self.assertEqual(size, len(rows))
                self.assertEqual(bool(edits), seed != final)
                self.assertTrue(all(x["eliminated"] > 0 for x in edits))
        with self.assertRaises(ValueError):
            loop.learn("ijr0", [], primes)
        with self.assertRaises(ValueError):
            loop.learn("ijrx", rows, primes)

    def test_frozen_domain(self):
        with self.assertRaises(ValueError):
            list(loop.cases(1048577, []))
        empty = loop.counts([0] * 4096)
        self.assertEqual(len(empty), 16*15*14)
        self.assertEqual(set(empty.values()), {0})
        self.assertEqual(set(loop.counts([1]*4096).values()), {13})


if __name__ == "__main__":
    unittest.main()
