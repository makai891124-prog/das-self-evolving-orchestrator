import unittest
from proofloop.rejoin import blind as b
from horizon10.joint import badsets, dual_check


class Rejoin(unittest.TestCase):
    def test_seal(self):
        self.assertEqual(b.seal34(), b.read(b.HOME / "freeze.json"))
        self.assertTrue(set(b.CITIES).isdisjoint(b.v33.CITIES))
        self.assertTrue(set(b.CITIES).isdisjoint(b.previous.INPUTS))

    def test_old(self):
        expected = [(2085, 1146, 94), (2110, 1121, 87)]
        for k, want in zip("ab", expected):
            p = b.read(b.HOME / ("prior_" + k + ".json"))
            self.assertEqual(tuple(p[q] for q in ["n", "changed", "miss"]), want)

    def test_learned(self):
        d = b.read(b.HOME / "induced.json")
        self.assertEqual(d["initial"]["result"]["stats"][2], 1)
        self.assertEqual(d["frozen"]["result"]["stats"], [5155, 714, 0, 2105])
        bits = d["frozen"]["selected"]
        x = b.Visit([0], 4, 2, [1], 2)
        for q in [
            b.Visit([0], 4, 2, [1], 0),
            b.Visit([1], 4, 2, [2], 2),
            b.Visit([0], 5, 2, [1], 2),
            b.Visit([0], 4, 3, [1], 2),
        ]:
            event = b.inputs(x, q, 2)
            self.assertEqual(b.mask(event) & bits == bits, b.same(bits, x, q))

    def test_low_cost(self):
        f = b.policies()[0]
        task = b.rt.Cut("petersen_graph", 2)
        r = ("cuts", "local", False, task, b.choices(task.d, 5, True), False)
        prior = b.play(f, r, None, 0, True)[0]
        d = b.read(b.HOME / "induced.json")
        report = b.challenged(f, r, prior, d)
        for c in report.values():
            self.assertEqual(c["memo_wrong"] + c["both_wrong"] + c["learned_wrong"], 0)
            self.assertEqual(c["frozen_avoid"] + c["learned_calls"], 4)
            self.assertLessEqual(c["both_calls"], c["memo_calls"])

    def test_joint(self):
        choices = {7, 11, 13, 14}
        excluded = badsets(4, choices)
        self.assertEqual(excluded, (15,))
        check = dual_check(4)
        check(choices, excluded)
        with self.assertRaises(ValueError):
            check(choices, ())

    def test_pay(self):
        rows = [
            dict(
                t=t,
                delta=dict.fromkeys(b.RIVALS, 1),
                restart=dict.fromkeys(b.RIVALS, -1),
            )
            for t in range(4)
        ]
        for key, data in b.summarize(rows)["paid"].items():
            self.assertEqual(data["near"][1], 4 // int(key[0]))
        with self.assertRaises(ValueError):
            b.summarize(rows[:3])
