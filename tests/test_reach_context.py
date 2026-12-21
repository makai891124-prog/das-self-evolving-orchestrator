import unittest
from proofloop.reach_context import (
    read,
    HERE,
    seal,
    infer,
    resources,
    quotient,
    e,
    project,
    issued,
    monitor,
    programs,
)
from itertools import product


class ContextTests(unittest.TestCase):
    def test_compiler(self):
        self.assertEqual(seal(), read(HERE / "context_lock.json"))
        d = infer()
        self.assertEqual(d["maps"], read(HERE / "context.json")["maps"])
        self.assertEqual(len(d["points"]), 6)
        self.assertEqual(
            sorted(k for k, v in d["maps"].items() if len(set(v)) == 1),
            ["(10, True)", "(14, True)", "(20, True)"],
        )
        cells = [p for z, p in d["points"]]
        self.assertEqual(
            len(set(quotient(e.JOBS[14], True, cells + [["field0", "field4"]]))), 7
        )
        self.assertEqual(len(set(quotient(e.JOBS[14], False, cells))), 7)

    def test_equal_cost_aliases(self):
        for u, v, k in product(range(1, 7), range(43), range(7)):
            i, j = e.allot(k, u, u, v)
            self.assertEqual(i + j, min(6, v // u))
            self.assertEqual(resources(("A", "A"), k), ("A",) * 6)

    def test_projection_and_shadow(self):
        a = (tuple(range(7)),) * 2
        fn = monitor(read(HERE / "monitor.json"))
        self.assertEqual(fn(project((a,), [0] * 7)), (True,) * 3)
        self.assertEqual(fn(project((a,), list(range(7)))), (False,) * 3)
        block = [e.Event(k, 10 + k, 6, 0, 0, 0, 0, 1) for k in range(7)]
        stream = [(0, block)] * 48
        before = programs()[0][1]
        after = read(HERE / "surgery.json")["source"]
        self.assertIsNone(issued(after, before, stream, list(range(7)), fn)["joint"])
        self.assertTrue(issued(after, after, stream, list(range(7)), fn)["joint"])
        with self.assertRaises(ValueError):
            issued(after, before, stream, [0] * 7, fn)
