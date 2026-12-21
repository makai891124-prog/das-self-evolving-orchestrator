import unittest
from itertools import permutations
from proofloop.boundary.ledger import HERE, read
from proofloop.boundary.induce import programs
from proofloop.boundary.signals import observe, compile_signals, allocate, route
from proofloop.boundary.experiment import isolated, plan, lock
from proofloop.boundary.assess import exact, gate
from proofloop.reconsider import make_rate, scorer
from proofloop.boundary_confirmation import seal


class TestBoundary(unittest.TestCase):
    def test_seals(self):
        self.assertEqual(lock(), read(HERE / "lock.json"))
        self.assertEqual(seal(), read(HERE / "second_lock.json"))
        self.assertEqual(programs(), read(HERE / "trained.json")["experiment"])

    def test_censoring(self):
        doc = read(HERE / "ledger.json")
        for tag, t in doc.items():
            self.assertEqual((t["total"], t["unexposed"]), (384, 192))
        d = read(HERE / "restored.json")["ledger"]
        for tag in ["r", "p"]:
            names = read(HERE.parent / "observe" / (tag + ".json"))["order"]

            def compare(n):
                return sum(
                    d[key][str(n)]["knn"] - d[key][str(n)]["own"] for key in names
                )

            self.assertEqual(compare(18), doc[tag]["vs_neighbor"])
            if tag == "p":
                self.assertGreater(compare(18) + compare(12), 0)

    def test_fee_matched_permutation(self):
        rows = [
            dict(choices={"on": k}, curves={"a": [0, 0, i], "b": [0, 0, 7 - i]})
            for i, k in enumerate("aabbbaba")
        ]
        exact_sum = 0
        for block in [rows[:4], rows[4:]]:
            samples = []
            for order in permutations(range(4)):
                if any(i == k for i, k in enumerate(order)):
                    continue
                samples.append(
                    sum(
                        row["curves"][block[j]["choices"]["on"]][2]
                        - row["curves"][row["choices"]["on"]][2]
                        for j, row in zip(order, block)
                    )
                )
            exact_sum += sum(samples) / len(samples)
        self.assertAlmostEqual(exact(rows, "on") / 3, exact_sum)

    def test_isolation(self):
        spec = read(HERE / "trained.json")
        src = spec["experiment"]["sources"]
        functions = compile_signals(src)
        x = [[i, i * i] for i in range(12)]
        y = list(range(12))
        with isolated(src) as send:
            a = send("observe", x, y, [])
            self.assertEqual(a, observe(functions, x, y))
            self.assertEqual(a, send("observe", x, [19 + 3 * v for v in y], []))
            choices = send([0, 4, 10], x, [1] * 12, [[1, 1], [200, 200]])
            self.assertTrue(all(i in [0, 1] for i in choices))
        with self.assertRaises(ValueError):
            observe(functions, x, y + [1])
        for stage in spec["stages"]:
            self.assertNotIn(route(stage, a, False), ["knn", "both"])
            self.assertEqual(allocate(stage, a, a), [15, 15])
        for p in plan(spec["stages"], [a, a]):
            self.assertEqual(p["visits"], 15)

    def test_abstention(self):
        cfg = read(HERE / "second.json")
        self.assertEqual(make_rate(), cfg["rate"])
        rate = scorer(cfg["rate"])
        for g in [[1] * 11 + [-80], [100] + [-4] * 11, [0] * 6]:
            self.assertLessEqual(rate(g), 0)
            self.assertEqual(rate(g), rate(g * 2))
        self.assertGreater(rate([5, 4, 6, 3, 1, -1]), 0)
        self.assertFalse(cfg["continue_allocation"])
        self.assertEqual(cfg["off"]["default"], "field4")
        self.assertFalse(cfg["on"]["conditional"])

    def test_tallies(self):
        names = []
        for key in ["small", "large", "confirmation"]:
            d = read(HERE / (key + ".json"))
            names += d["order"]
            self.assertEqual(d["episodes"], 384)
            self.assertFalse(set(d["frequency"]["off"]) & {"both", "knn"})
            self.assertEqual(
                sum(int(k) * v for k, v in d["frequency"]["visits"].items()), 15 * 384
            )
            for k, v in d["tests"].items():
                a, b = k.split("-")
                self.assertEqual(d["losses"][b] - d["losses"][a], v["net"])
                self.assertEqual(v["net"], sum(v["domains"]))
                self.assertEqual(v["passed"], gate(v["domains"]))
        self.assertEqual(len(set(names)), 18)
