import unittest
from random import Random
from proofloop.renew_paths import (
    Store,
    derive,
    setup,
    exact,
    DESIGNS,
    MUTANT,
    PRIOR,
    read,
    HERE,
    lock,
)


class Tracing(unittest.TestCase):
    def test_unseen_states(self):
        rng = Random(40592)
        table, tree = setup()
        a = Store("combined", table, tree)
        b = Store("trace", table, tree)
        for i in range(3500):
            s, k, _ = rng.choice(DESIGNS)
            key = (rng.choice((s, PRIOR[1], MUTANT)), s, k)
            p = tuple(
                rng.randint(0, h) for h in (1000000, 1000000, 45, 45, 50, 50, 1, 1, 6)
            )
            correct = exact(key, p)
            answer, reads = derive(key, p)
            self.assertEqual(answer, correct)
            other = tuple(v if j in reads else 0 for j, v in enumerate(p))
            self.assertEqual(exact(key, other), correct)
            for store in a, b:
                self.assertEqual(store.ask(key, p), correct)
                self.assertEqual(store.ask(key, other), correct)

    def test_lock(self):
        self.assertEqual(lock(), read(HERE / "second.json"))
        z = read(HERE / "revision.json")
        for row in z["rounds"]:
            self.assertEqual(row["costs"][row["best"]][0], 0)

    def test_unknown_does_not_close(self):
        s = "def use(x,y,a,b,t,d,k): return 0 if a>3 else 2"
        key = (s, "def use(x,y,a,b,t,d,k): return 0", 0)
        store = Store("trace", *setup())
        self.assertFalse(store.ask(key, (4, 0, 0, 0, 2, 2, 0, 0, 0)))
        self.assertFalse(store.ask(key, (8, 9, 0, 3, 2, 2, 0, 0, 1)))
        self.assertTrue(store.ask(key, (8, 9, 4, 3, 2, 2, 0, 0, 1)))
        self.assertEqual(store.stats["reuse_unknown"], 1)
