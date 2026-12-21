import unittest
from proofloop.consequence.unseen import lock
from proofloop.consequence.economy import (
    HERE,
    read,
    hull,
    spend,
    resolve,
    jobs,
    models,
    active,
    EARLY,
    LATE,
    play,
)


class TestConsequence(unittest.TestCase):
    def test_replayed_operating_points(self):
        from proofloop.consequence_confirm import seal
        from proofloop.consequence_review import evolve

        self.assertEqual(seal(), read(HERE / "confirmation_lock.json"))
        self.assertEqual(evolve(), read(HERE / "revision.json"))
        for tag in ("r", "p", "s", "confirmation"):
            report = read(HERE / (tag + ".json"))
            self.assertEqual(report["n"], 6 * 64 * 31)
            for name, row in report["strategies"].items():
                if "_off_" in name:
                    self.assertEqual(row["totals"][2], 0)
                self.assertEqual(row["totals"], [sum(c) for c in zip(*row["domains"])])
                if "limited" in row:
                    for steps, cost in row["limited"]["usage"]:
                        self.assertLessEqual(steps, 64 * 31 * 6)
                        self.assertLessEqual(cost, row["limited"]["limit"])
            if tag == "confirmation":
                v = report["verdict"]
                for mode in ("on", "off"):
                    for context in ("same", "next"):
                        base = v[mode + "_" + context + "_hold"]["total"]
                        for phase in ("before", "revised"):
                            t = v[mode + "_" + context + "_" + phase]["total"]
                            self.assertEqual(base[0] - t[0], t[4] + t[6])

    def test_integrity(self):
        self.assertEqual(lock(), read(HERE / "lock.json"))
        self.assertTrue(set(EARLY).isdisjoint(LATE))
        self.assertEqual(set(EARLY + LATE), set(range(64)))
        claims = read(HERE / "effects.json")
        self.assertEqual(len(claims), 31)
        self.assertEqual(
            [x["index"] for x in claims if x["category"] == "mistake"], [13, 14, 16, 17]
        )
        self.assertEqual(sum(x["category"] == "missed" for x in claims), 5)
        self.assertEqual(sum(x["category"] == "saved" for x in claims), 13)

    def test_resources(self):
        c = hull(
            [
                [10, 3, 0, "a"],
                [8, 3, 0, "a"],
                [7, 5, 0, "b"],
                [9, 6, 0, "c"],
                [1, 7, 0, "d"],
            ]
        )
        self.assertEqual(len(c), 2)
        self.assertEqual(spend([c], 6)["cycles"], 3)
        self.assertEqual(spend([c], 7)["cycles"], 7)
        with self.assertRaises(ValueError):
            spend([c], 1)
        cfg = read(HERE / "policy.json")
        self.assertEqual(cfg["repairs"], models())
        for stage in cfg["stages"]:
            self.assertEqual(stage["on"]["limit"], stage["off"]["limit"])
            self.assertEqual(stage["off"]["training"][2], 0)
            for mode in ["off", "on"]:
                self.assertLessEqual(stage[mode]["training"][1], stage[mode]["limit"])
                self.assertEqual(len(stage[mode]["selection"]), 31)

    def test_no_advice(self):
        for spec in jobs():
            for action in ("knn", "field10", "field0"):
                a, b = resolve((action, "field4", {}), spec, True)
                self.assertFalse(set([a, b]) & {"both", "knn"})
        r = [
            None,
            None,
            {"own": ([9, 8, 6, 4, 3, 2, 1], []), "field4": ([9, 7, 3, 3, 3, 3, 3], [])},
        ]
        self.assertEqual(play(r, ("own", "own"), 3), 1)
        self.assertEqual(play(r, ("own", "field4"), 3), 3)
        self.assertEqual(play(r, ("own", "field4"), 6), 1)

    def test_recovery_is_paid(self):
        row = [
            "field0",
            "field4",
            {
                "field0": [[100] * 7, [0] * 7],
                "field4": [[100, 99, 80, 70, 40, 30, 0], [0, 1, 2, 3, 4, 5, 6]],
            },
        ]
        spec = jobs()[0]
        self.assertEqual(spec[:3], ["all", "field0", "field4"])
        v = active(
            {"t": dict(rows=[row] * 64)},
            0,
            False,
            dict(field0=10000, field4=10000),
            6,
            "def recover(x,u,v): return 3",
        )
        self.assertEqual(v[1], 32 * 12 * 10000)
        self.assertEqual(v[0], 32 * 140)
        self.assertEqual(v[6:], [32 * 30, 32 * 70, 96, 32])
