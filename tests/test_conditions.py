import json
from pathlib import Path
from importlib.util import find_spec
import unittest
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
P = ROOT / "proofloop" / "conditions"


def read31(name):
    return json.loads((P / (name + ".json")).read_bytes())


class Conditions(unittest.TestCase):
    def test_no_unearned_repairs(self):
        self.assertEqual(len(read31("result")["attempts"]), 17)
        self.assertFalse(read31("result")["ranked"])
        self.assertFalse(read31("learned")["policies"]["learned"]["leaves"])
        self.assertEqual(len({r["text"] for r in read31("challenge").values()}), 1)
        fix = read31("repair")
        self.assertEqual(fix["trials"], 1050)
        self.assertEqual(fix["selected"]["leaves"], {"[1]": 2, "[2]": 0})
        self.assertEqual(len(fix["survivors"]), 1)

    def test_crosschecks(self):
        c = Counter()
        for tag in ["graphs", "tables", "bits", "bbob"]:
            d = read31(tag)
            for off in ["False", "True"]:
                a = d[off]
                self.assertEqual(len(a["deltas"]), 2 * a["twins"]["pairs"])
                self.assertEqual(a["all"]["n"], len(a["deltas"]))
                c.update(a["twins"])
                c.update(a["all"]["ablations"])
                for k, r in a["all"]["new_vs"].items():
                    counts = Counter(v[k] for name, w, m, v in a["deltas"])
                    self.assertEqual(r, [counts[1], counts[-1]])
                self.assertEqual(a["all"]["new_vs"]["first_no_check"], [0, 0])
                for _, world, action, row in a["deltas"]:
                    self.assertIn(action, (0, 2))
                    self.assertEqual(row[("forget", "reuse", "verify")[action]], 0)
                    c[(world, row["strict"])] += 1
        self.assertEqual(
            (c["pairs"], c["same_code_disjoint"], c["same_input_disjoint"]),
            (904, 187, 0),
        )
        self.assertEqual(c["first_no_check"], 24)
        self.assertEqual((c["shifted", 1], c["shifted", -1]), (27, 64))

    def test_opposite_pivots(self):
        for v in json.loads(
            (ROOT / "horizon10" / "anchored.json").read_bytes()
        ).values():
            c = v["counts"]
            self.assertEqual((c["exclusive_23"], c["exclusive_32"]), (3579, 56))
            self.assertEqual(set(v["examples"]), {"23", "32"})
        for v in json.loads((ROOT / "horizon10" / "width.json").read_bytes()).values():
            self.assertEqual(v["counts"]["branches33"], {"2": 142, "3": 1})

    @unittest.skipUnless(
        all(
            find_spec(m) for m in ["ioh", "scipy", "numpy", "sklearn", "networkx", "z3"]
        ),
        "optional dependencies",
    )
    def test_prefix_and_budget(self):
        from proofloop.conditions.blind import Cut, sealed, decision

        self.assertEqual(sealed(), read31("freeze"))
        for old, expected in [(6, 2), (5, 0), (-100, 0)]:
            self.assertEqual(
                decision(([[0] * 11] * 14, [5] * 14, [1] * 11, old))[0]["learned"],
                expected,
            )
        task = Cut("karate_club_graph", 123)
        paid = [task.buy([1] * task.d) for _ in range(17)]
        with self.assertRaises(ValueError):
            task.finish(paid)
        paid.append(task.buy([-1] * task.d))
        self.assertEqual(task.finish(paid), 0)
        task.buy([0] * task.d)
        with self.assertRaises(ValueError):
            task.finish(paid)
