import unittest
from itertools import product
from proofloop.reach import abstract as a
from proofloop.reach.blind import *
from proofloop.reach.induce import features, classify


class FutureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.model = read(HERE / "monitor.json")
        cls.relation = check_relation(read(HERE / "inferred.json")["relation"])
        cls.apply = staticmethod(monitor(cls.model))

    def test_protocol(self):
        self.assertEqual(seal(), read(HERE / "lock.json"))
        self.assertEqual(self.model["domain"], 16129)
        self.assertEqual(self.model["trace"][-1]["errors"], 0)
        self.assertFalse(read(HERE / "validated.json")["passed"])

    def test_premature(self):
        r = read(HERE / "history.json")["case"]
        self.assertEqual(r["totals"], [-62007, -62007, 1615183])
        self.assertEqual(r["steps"][1]["actual"], [0, 0, 0])
        self.assertEqual(r["steps"][1]["closed"], [False] * 3)
        self.assertTrue(all(r["steps"][1]["possible"]))
        self.assertIsNone(r["joint"])

    def test_identical_lists_are_not_a_certificate(self):
        self.assertEqual(self.apply((((0, 1), (0, 1)),)), (False, False, False))
        self.assertEqual(self.apply((((0,), (1,)),)), (True, False, True))
        self.assertEqual(self.apply((((3,), (3,)),)), (False, True, False))
        self.assertEqual(self.apply((((0,), (0,)),)), (True, True, True))
        self.assertEqual(self.apply((((0,), (0,)), ((3,), (3,)))), (False, True, False))

    def test_current_inactivity(self):
        f = "def use(x,y,a,b,t,d,k): return 0 if t<9 else 2"
        g = "def use(x,y,a,b,t,d,k): return 0"
        state = (0, 0, False, False, (0, 1, 0, 6), 3, 0)
        self.assertFalse(any(self.apply(envelope(f, 0, state))))
        self.assertTrue(all(self.apply(envelope(g, 0, state))))

    def test_unknown_syntax_and_overflow(self):
        box = ((0, 10**9),) * 7
        for src in [
            "return a*b",
            "return a/b",
            "return 7",
            "return a+100",
            "return [1][0]",
        ]:
            self.assertIsNone(a.possible("def use(x,y,a,b,t,d,k): " + src, box))

    def test_future_coverage(self):
        for s, k, _ in programs()[1] + [(read(HERE / "surgery.json")["source"], 0, 6)]:
            for t, d in [(1, 0), (5, 0), (11, 1), (30, 3), (90, 9)]:
                start = (0, 1, 0, 6)
                now, later = a.future(s, False, start, t, d, k)
                for step in (0, 1):
                    try:
                        q = e.decide(s, *start, t, d + step, k)
                    except KeyError as err:
                        # One archived program contains division after an
                        # unconditional earlier exit. Probe that unreachable state too.
                        self.assertIs(err.args[0], ast.Div)
                        self.assertEqual(now, tuple(range(7)))
                        self.assertEqual(later, tuple(range(7)))
                        continue
                    self.assertIn(max(q, 0), now)
                    if q < 0:
                        self.assertIn(0, later)
                        continue
                    for inc in ((0, 0, 0, 0), (12, 32, 4, 3), (0, 0, 21, 21)):
                        v = tuple(x + y for x, y in zip(start, inc))
                        self.assertIn(
                            max(0, e.decide(s, *v, t + 1, d + step, k)), later
                        )

    def test_reset_is_outside_contract(self):
        s = "def use(x,y,a,b,t,d,k): return -1"
        event = e.Event(0, 1, 6, 0, 0, 0, 0, 0)
        route = [(j, [event] * 7) for j in (0, 0, 1)]

        def path(reset):
            return [v[2] for v in e.act(route, s, 2, reset=reset)]

        self.assertEqual(path(False), [2, 0, 0])
        self.assertEqual(path(True), [2, 0, 2])

    def test_broken_relation(self):
        z = [list(v) for v in self.relation]
        z[1][1] = 1
        with self.assertRaises(ValueError):
            check_relation(z)
