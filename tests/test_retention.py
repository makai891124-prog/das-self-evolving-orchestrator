import unittest
import json
from pathlib import Path
from importlib.util import find_spec

ROOT = Path(__file__).resolve().parents[1]
D = ROOT / "proofloop" / "retention"
H = ROOT / "horizon10"


def doc(name):
    return json.loads((D / (name + ".json")).read_bytes())


class Receipts(unittest.TestCase):
    def test_stall(self):
        r = doc("prior")["counts"]
        self.assertEqual(sum(v["totals"]["runs"] for v in r.values()), 1176)
        self.assertEqual(
            sum(v["totals"]["duplicates"] for k, v in r.items() if "bits" in k), 1218
        )
        self.assertEqual(doc("recovered")["stalled"], ["bits"])
        self.assertEqual(len(doc("replies")) + len(doc("cells")), 28)
        self.assertTrue(
            all(v.get("error") for v in doc("generations")["traces"].values())
        )
        self.assertEqual(doc("choice")["cover"], [12])

    def test_signal(self):
        data = json.loads((H / "capacity_delay.json").read_bytes())
        self.assertEqual(
            [data["old"][str(i)].get("size") for i in range(1, 5)], [7, 6, 5, 4]
        )
        self.assertEqual(
            [data["expanded"][str(i)].get("size") for i in range(4, 7)], [None, 6, 4]
        )
        self.assertEqual([v["new"] for v in data["growth"].values()], [149] * 3)


@unittest.skipUnless(
    all(find_spec(m) for m in ["ioh", "numpy", "scipy", "z3", "sklearn"]),
    "optional experiment dependencies",
)
class Proof(unittest.TestCase):
    def test_corrupted_law(self):
        from proofloop.retention.blind import certify, trim, seal

        self.assertEqual(seal(), doc("freeze"))
        rules = certify(doc("choice")["selected"])
        self.assertEqual(rules, doc("cuts")["rules"])
        self.assertEqual(trim([4, 2, 5, 5, 4], rules), [0])
        self.assertFalse(trim([5, 4, 4, 4], rules))
        self.assertFalse(trim([2, 4, 1000001], rules))
        m = doc("choice")["selected"]
        m[2] = "a"
        self.assertFalse(any(certify(m)["y"].values()))
        with self.assertRaises(ValueError):
            certify(["a*b", "y", "x"])

    def test_budget_and_state(self):
        from proofloop.retention.blind import Batch, Bits, choices, np

        r = ("bits", "1", False, Bits(1, 50, 17), choices(50, 2912345, True), False)
        p = doc("choice")["selected"]
        b = Batch([r])
        with self.assertRaises(ValueError):
            Batch([r, r])
        with self.assertRaises(ValueError):
            b.play(p, horizon=17)
        with self.assertRaises(ValueError):
            b.play(p, seed=[np.zeros((1, 1))] * 2)
        live, st = b.play(p, continuation=True)
        self.assertEqual(b.play(p), live)
        self.assertEqual(st[0].shape, (1, 50))
        self.assertEqual(len(live[0]["path"]), 4)
        self.assertEqual(b.play(p, mask=[list(range(13))]), b.play(p, mode="wipe"))
