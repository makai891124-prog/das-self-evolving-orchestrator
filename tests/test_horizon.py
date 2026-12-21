import unittest
from dataclasses import replace
from proofloop.horizon import events as e
from proofloop.horizon import settle as s
from proofloop.horizon.blind import seal
from proofloop.horizon.evolve import trials


class Audit(unittest.TestCase):
    def test_prior(self):
        d = e.read(e.ROOT / "origins.json")
        self.assertEqual(sum(d["components"]), -549244)
        self.assertEqual(d["rotations"]["(1, False)"][1][:2], [3623, -35972])
        self.assertEqual(trials("[[3,3],[0,6],[1,5]]"), [[0, 6], [1, 5]])

    def test_ceiling(self):
        for k in range(7):
            for cap in range(50):
                i, j = e.allot(k, 5, 8, cap)
                self.assertTrue(i <= k and j <= 6 - k and 5 * i + 8 * j <= cap)
                self.assertEqual(e.allot(k, 8, 8, None), (k, 6 - k))

    def test_isolation(self):
        block = [e.Event(9 - i, 21, 6, 0, i, 1, i, 6 - i) for i in range(7)]
        route = [(0, block), (0, block), (1, block), (1, block)]
        src = "def use(x,y,a,b,t,d,k): return -1 if d else (6 if x else 0)"

        def path(seq):
            return [v[2] for v in e.act(seq, src, 1)]

        alt = [(d, [replace(o, loss=o.loss * 100) for o in x]) for d, x in route]
        self.assertEqual(path(alt), [1, 6, 0, 0])
        self.assertEqual(path(route), path(alt))
        self.assertEqual(path(route[:2]), path(route)[:2])
        self.assertEqual([v[2] for v in e.act(route, src, 1, reset=True)], [1, 6, 1, 6])
        self.assertEqual([v[2] for v in e.act(route, src, 1, blank=True)], [1, 0, 0, 0])

    def test_alias(self):
        row = ["field0", "field0", {"field0": [list(range(6, -1, -1)), list(range(7))]}]
        for k in range(7):
            v = e.event([row], [0], [("field0", "field0")], k, {"field0": 10}, None)
            self.assertEqual(v, e.Event(0, 60, 6, 0, 0, 0, 0, 0))

    def test_unknown_conflict_and_censoring(self):
        row = {"prefix": [{"a": 1}, {"a": 2}]}
        b = {(1,): {(1, 0, -1)}}
        self.assertEqual(s.first(row, ["a"], [b, b]), (1, (1, 0, -1)))
        for table in [{}, {(1,): {(-1, 0, 1)}}, {(2,): {(1, 0, -1)}}]:
            self.assertEqual(s.first(row, ["a"], [b, table]), (None, None))
        self.assertEqual(s.first({"prefix": [{"a": 1}]}, ["a"], [b]), (None, None))

    def test_late_reversal(self):
        t = dict(
            receipt=dict(g=[-3, 6, -5]),
            totals=dict(information=4, after_pilot=1),
            blank=9,
            reset=9,
            alternative=9,
        )
        r = s.compact(t)
        self.assertTrue(r["reversal"] and r["censored"])
        self.assertFalse(r["late_gain"])
        self.assertIsNone(r["sustained"])
        t["receipt"]["g"].append(10)
        self.assertEqual(s.compact(t)["sustained"], 4)
        self.assertTrue(s.compact(t)["late_gain"])
        t["totals"]["information"] = 0
        self.assertFalse(s.compact(t)["late_gain"])

    def test_lock(self):
        self.assertEqual(seal(), e.read(e.ROOT / "lock.json"))
        self.assertEqual(
            sorted(i for block in e.BLOCKS for i in block), list(range(64))
        )
