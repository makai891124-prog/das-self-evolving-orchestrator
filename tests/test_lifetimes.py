import json
from pathlib import Path
from importlib.util import find_spec
import unittest

R = Path(__file__).resolve().parents[1]
P = R / "proofloop" / "lifetimes"


def read30(k):
    return json.loads((P / (k + ".json")).read_bytes())


class Archive(unittest.TestCase):
    def test_stress(self):
        r = read30("origin")
        self.assertEqual(r["actions"]["stress"]["path"], 158)
        self.assertEqual(r["changed_only"]["kept_other_seed"], 152)
        self.assertEqual(r["actions"]["natural"]["path"], 0)
        self.assertEqual(read30("learning")["audit"]["unique"], 1)
        self.assertEqual(
            sum(
                len(read30(k))
                for k in ["model", "retry", "lessons", "parts", "self", "revision"]
            ),
            73,
        )

    def test_composition(self):
        data = read30("fixed")
        self.assertEqual(data["initial"]["incorrect"], 517)
        self.assertEqual(data["attempts"][data["chosen"]]["incorrect"], 0)
        self.assertTrue(data["chosen"].startswith("patch"))
        self.assertEqual(read30("plan")["rule"]["valid"], [["score", 1, 1]])

    def test_latency(self):
        j = json.loads((R / "horizon10" / "when.json").read_bytes())
        self.assertEqual(
            {k: v["size"] for k, v in j["codes"].items()},
            dict(early=9, one_read=9, old_flexible=6, arrival=7),
        )
        for block in j["panels"].values():
            self.assertEqual(block["counts"]["late_outside_early"], 115)
            self.assertEqual(block["counts"]["both_outside_single"], 99)


@unittest.skipUnless(
    all(find_spec(m) for m in ["ioh", "numpy", "scipy", "z3", "sklearn"]),
    "optional experiment dependencies",
)
class Memory(unittest.TestCase):
    def test_changed_state(self):
        from proofloop.lifetimes.blind import (
            policies,
            step,
            freeze30,
            synthesize,
            bound,
        )

        self.assertEqual(freeze30(), read30("freeze"))
        f, bad, w, a = policies()
        self.assertNotEqual(step(bad, [5, -8], -2, 0, [])[0], [[5, -8], -2])
        m, q, _ = step(f, [5, -8], -2, 0, [])
        self.assertEqual(m, [[5, -8], -2])
        self.assertEqual(step(f, [1, 2], -2, 1, m)[0], [[1, 2], -2])
        self.assertEqual(step(f, [1, 2], -3, 1, m)[0], m)
        self.assertEqual(synthesize()["chosen"], ("score", 1, 1))
        with self.assertRaises(ValueError):
            bound([[0] * 80] * 8, 10)

    def test_budget_and_recheck(self):
        from proofloop.lifetimes.blind import (
            policies,
            roll,
            execute30,
            Bits,
            choices,
            recheck,
        )

        f = policies()[0]
        r = ("bits", "1", False, Bits(1, 50, 17), choices(50, 2912345, True), False)
        u = execute30(f, r)
        for i in range(3):
            v = roll(f, r, u["memory"], ["", i, i])
            expected = [u, execute30(f, r, u["memory"]), recheck(f, r, u["memory"][0])][
                i
            ]
            self.assertEqual(v["path"], expected["path"])
            self.assertEqual(v["loss"], expected["loss"])
