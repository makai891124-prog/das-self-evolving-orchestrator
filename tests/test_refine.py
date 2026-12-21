import importlib.util, unittest
from unittest.mock import patch
from random import Random
from combinatorics.transversal import profile, analyze, expand


class Covers(unittest.TestCase):
    def test_prime_field(self):
        for n, count in [(2, 0), (3, 1), (5, 3)]:
            g = tuple((i + j) % n for i in range(n) for j in range(n))
            r, m = analyze(g)
            self.assertEqual(r["resolutions"], count)
            self.assertEqual(r["compatible"], count * (count - 1) // 2)
            self.assertEqual(len(m), count)

    def test_reversible(self):
        g = tuple((i + j) % 5 for i in range(5) for j in range(5))
        qs, r = expand([g], 1)
        self.assertTrue(all(0 in row["adjacent"] for row in r[1:]))


@unittest.skipUnless(
    importlib.util.find_spec("z3"), "install the optional z3-solver dependency"
)
class Guards(unittest.TestCase):
    def test_checked(self):
        from proofloop.refine.engine import revised, initialize, part, entry

        self.assertEqual(len(revised()), 24)
        self.assertEqual(len(initialize()[0]), 24)

    def test_changed_semantics(self):
        from proofloop.refine.logic import obligation, SOURCES, read, HERE, e

        r = read(HERE / "refit.json")["rules"][1][0]
        s = SOURCES[1]
        self.assertIsNone(obligation(s, 0, r))
        self.assertIsNotNone(obligation(s, 0, r, False))
        self.assertEqual(e.decide(s, 0, 1, 1, 0, 1, 0, 1), 0)
        self.assertEqual(e.decide(s, 1, 1, 1, 1, 2, 0, 1), 1)
        self.assertIsNotNone(obligation(s, 0, ["t>=0"]))

    def test_abstain_on_fault(self):
        from proofloop.refine.engine import SOURCES, entry, parsed

        with self.assertRaises(ValueError):
            parsed("open(x) == 0")
        with self.assertRaises(ValueError):
            parsed("x % 0 == 1")
        s = SOURCES[3]
        self.assertFalse(entry("Y", (s, s, 1), (1000000, 0, 10, 5000, 1, 1, 0, 0, 0)))
        with self.assertRaises(ValueError):
            entry("Y", (s, s, 1), (-1,) * 9)

    def test_independent(self):
        import proofloop.refine.engine as eng

        rng = Random(23125)
        eng.revised()
        eng.part.cache_clear()
        with patch.object(eng, "exact", side_effect=AssertionError), patch.object(
            eng, "initialize", side_effect=AssertionError
        ):
            for s in eng.SOURCES:
                for _ in range(100):
                    p = tuple(
                        rng.randint(0, n) for n in (900, 900, 48, 48, 52, 52, 1, 1, 5)
                    )
                    k = rng.randint(0, 6)
                    key = (s, s, k)
                    if eng.query("Y", key, p):
                        for i in range(6):
                            v = [
                                eng.e.Event(
                                    j, 3 * j, 0, 0, 0, rng.randrange(10000), 0, 4
                                )
                                for j in range(7)
                            ]
                            p, delta, _ = eng.step(
                                key, p, (p[-1] + rng.randrange(2), v)
                            )
                            self.assertFalse(any(delta))

    def test_price(self):
        from proofloop.refine.engine import read, HERE, choose

        z = read(HERE / "prices.json")
        for item in z["panels"].values():
            self.assertEqual(choose(item["costs"], item["results"]), item["choice"])
