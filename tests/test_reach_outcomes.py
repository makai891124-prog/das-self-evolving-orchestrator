import unittest
from proofloop.reach.lab import HERE, read


class Receipts(unittest.TestCase):
    def test_cohorts(self):
        for tag in ("r", "s", "p", "confirmation"):
            d = read(HERE / (tag + ".json"))
            m = d["cohort" if tag != "confirmation" else "original_cohort"]
            rows = m["dates"]
            self.assertEqual(len(rows), 396)
            self.assertEqual(m["summary"]["joint"], sum(t[1] is not None for t in rows))
            self.assertEqual(
                m["summary"]["legacy"], sum(t[0] is not None for t in rows)
            )
            for legacy, joint, *fields in rows:
                if legacy is not None:
                    self.assertLessEqual(joint, legacy)
                self.assertEqual(joint, None if None in fields else max(fields))
            for i in range(3):
                self.assertEqual(
                    m["summary"]["partial"][i], sum(t[2 + i] is not None for t in rows)
                )

    def test_fourth(self):
        d = read(HERE / "confirmation.json")
        for kind, tests in d["scores"].items():
            self.assertEqual(len(tests), 62)
            for key, modes in tests.items():
                for name, rows in modes.items():
                    for row in rows:
                        for t, last in zip(row["partial"], row["last"]):
                            if t is not None:
                                self.assertLessEqual(last, t)
                        if "True" in key:
                            self.assertEqual(row["tools"], 0)
                        if kind == "calls":
                            self.assertEqual(row["calls"], 2304)
                        else:
                            bound = sum(
                                384 * v["actions"]["field4"][2]
                                for v in d["telemetry"].values()
                            )
                            self.assertLessEqual(row["cycles"], bound)
                if "new" in modes:
                    for a, b in zip(modes["new"], modes["fixed_shadow"]):
                        self.assertEqual(
                            (a["loss"], a["cycles"]), (b["loss"], b["cycles"])
                        )
        z = d["scores"]["calls"]["(23, True)"]
        self.assertTrue(all(r["joint"] is None for r in z["fixed_shadow"]))
        self.assertTrue(all(r["joint"] == 11 for r in z["new"]))
        self.assertTrue(all(r["last"][1] > 11 for r in z["fixed_shadow"]))
