import json
from pathlib import Path
from unittest import TestCase, skipUnless
from importlib.util import find_spec
from horizon10.options import front, advance, joins, covers, ROOT, depth
from itertools import product

if find_spec("ioh") and find_spec("z3"):
    from proofloop.closure import blind as lib


class Joint(TestCase):
    def test_unordered(self):
        self.assertEqual(
            set(front([(4, 0), (0, 4), (2, 1), (1, 1), (0, 4)])),
            {(4, 0), (0, 4), (2, 1)},
        )
        self.assertEqual(
            set(front([(0, 0, 0), (0, 1, 1), (3, 0, 0)])), {(0, 1, 1), (3, 0, 0)}
        )
        self.assertFalse(covers([(279, 279), (276, 280)], (277, 280)))
        self.assertEqual(
            depth([(279, 279), (276, 280)]), depth([(279, 279), (277, 280)])
        )

    def test_equivalence(self):
        P = {(0, 2): None, (3, 0): None}
        self.assertEqual(set(front([x for x, _ in joins(P, (7, 7))])), set(P))
        self.assertEqual(set(front([x for x, _ in joins(P, (8, 7))])), {(3, 2)})

    def test_archive(self):
        report = json.loads((ROOT / "options.json").read_bytes())
        bridges = json.loads((ROOT / "bridges.json").read_bytes())
        self.assertEqual(len(report), 3)
        for k, r in report.items():
            self.assertEqual(
                r["counts"],
                dict(compared=2165, old_conflicts=419, fresh_goals=111, new_skyline=85),
            )
            self.assertEqual(r["census"]["(True, 'expanded')"], 73)
            self.assertEqual(bridges[k]["pairs"], 4)
            self.assertEqual(bridges[k]["peak_count"], 1)


@skipUnless(
    find_spec("ioh") and find_spec("z3"), "needs the published replay environment"
)
class Operators(TestCase):
    def test_repair(self):
        lib.check()
        data = lib.read(lib.HOME28 / "induced.json")
        self.assertEqual(data["metric"]["correct"], 144)
        self.assertEqual(len(data["operators"]["programs"]), 8)
        self.assertEqual(len(data["rules"]), 4)
        self.assertTrue(all(sum(r["usage"].values()) == 106 for r in data["rules"]))

    def test_replay(self):
        G = [{(i + 1) % 12, (i + 3) % 12} for i in range(12)]
        F = [(i % 4, i % 3, i % 5) for i in range(12)]
        source = lib.read(lib.HOME28 / "induced.json")["metric"]["program"]
        result = lib.margins(G, F, range(12), source)
        self.assertEqual(result["stats"]["errors"], 0)
        self.assertIsNotNone(result["witness"])

    def test_budget(self):
        t = lib.Black(2, 3, 2)
        spec = lib.choices(3, 4500, True)
        plan = lib.read(lib.HOME28 / "induced.json")
        for flag in ("learned", "no_feedback", "static", "no_state"):
            v, p, x = lib.do(t, spec, True, plan, flag)
            self.assertEqual(len(x), 4)
            self.assertEqual(t.problem.state.evaluations, 18)

    def test_non_program(self):
        with self.assertRaises(Exception):
            lib.apply(
                "def step(X,Y,M):\n    import time\n    return X[0],[]",
                [(0, [1, 2])],
                [],
            )
