import unittest
from importlib.util import find_spec

if find_spec("z3"):
    from proofloop.option.blind import *
    from proofloop.option.bbob import live, choices


@unittest.skipUnless(find_spec("z3"), "requires historical dependencies")
class Options(unittest.TestCase):
    def sample(self):
        return Task(
            "field0",
            "field4",
            1,
            1,
            6,
            [0, 0, 4, 4, 4, 4, 9],
            [0, 1, 1, 3, 4, 4, 4],
            [99, 99, 95, 95, 95, 95, 90],
            [99, 98, 98, 96, 95, 95, 95],
        )

    def test_frozen(self):
        self.assertEqual(read(HOME / "lock.json"), seal())

    def test_board(self):
        t = self.sample()
        for axes in ((), (2, 3, 4), (5, 11)):
            model, z = build(lattice([t]), axes)
            i, j, *_ = run(t, model)
            self.assertEqual(i + j, 6)
            self.assertEqual(z, value(t, i, j))
            self.assertEqual(z, min(value(t, q, 6 - q) for q in range(7)))
        with self.assertRaises(ValueError):
            value(t, 4, 3)

    def test_never_read_unbought(self):
        class Guard:
            def __getitem__(self, k):
                raise ValueError("oracle read")

        t = self.sample()
        u = Task(t.a, t.b, 1, 1, 6, t.x, t.y, Guard(), Guard())
        for p in policies(False).values():
            self.assertEqual(run(t, p), run(u, p))
            log = []
            i, j, *_ = run(u, p, log=log)
            safe = Task(t.a, t.b, 1, 1, 6, t.x[: i + 1], t.y[: j + 1], Guard(), Guard())
            self.assertEqual(run(u, p), run(safe, p))

    def test_timing(self):
        from dataclasses import replace

        t = self.sample()
        for p in policies(False).values():
            self.assertEqual(run(t, p), run(replace(t, pa=91, pb=91, ceiling=546), p))
            for a, b in ((2, 5), (7, 1), (7, 7), (10, 12), (1, 4)):
                q = replace(t, pa=a, pb=b)
                i, j, *_ = run(q, p)
                self.assertLessEqual(price(q, i, j), 6)

    def test_live(self):
        class Dummy:
            def __init__(self):
                self.state = self.optimum = self.current_best = self
                self.y = 0

            def reset(self):
                self.evaluations = 0

            def __call__(self, x):
                self.evaluations += 1
                return 0

        for p in [0, 3, 6, *policies(False).values()]:
            q = live(Dummy(), choices(5, 44, True), p, False)
            if type(p) == int:
                self.assertEqual(q[1], p)
