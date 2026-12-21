import unittest
from importlib.util import find_spec
from pathlib import Path
import json

D = Path(__file__).resolve().parents[1] / "proofloop" / "retention"


def get(k):
    return json.loads((D / (k + ".json")).read_bytes())


class FrozenEvidence(unittest.TestCase):
    def test_followup(self):
        follow = get("transfer")
        for r in follow.values():
            self.assertEqual(r["total"]["v28_fuel_exhausted"], 144)
            self.assertIsNone(r["total"]["v28_matched"])
            self.assertEqual(r["checks"]["old_hostile_shift1"]["path"], 144)
            self.assertEqual(r["checks"]["new_hostile_shift1"]["path"], 0)
            self.assertEqual(r["checks"]["revision_vs_frozen"]["path"], 0)

    def test_paths(self):
        rows = [
            get(k)[flag]
            for k in ["tables", "bits", "bbob"]
            for flag in ["False", "True"]
        ]
        self.assertEqual(sum(d["total"]["n"] for d in rows), 1160)
        self.assertTrue(all(d["tests"]["certified"]["path"] == 0 for d in rows))
        self.assertEqual(sum(d["hist"]["missed"] for d in rows), 1)
        self.assertEqual(sum(d["tests"]["shift1"]["path"] for d in rows), 16)
        self.assertEqual(
            sum(a["carry_vs_reset"]["path"] for d in rows for a in d["follow"]), 7
        )
        self.assertEqual(get("revision")["reopened"]["expanded"], [11, 12])

    @unittest.skipUnless(
        all(find_spec(m) for m in ["ioh", "numpy", "scipy", "z3", "sklearn"]),
        "optional experiment dependencies",
    )
    def test_solver_and_emitter(self):
        from proofloop.retention_transfer import locks, conflict, equivariant

        self.assertEqual(locks(), get("lock2"))
        self.assertEqual(equivariant(get("choice")["selected"]), [])
        self.assertEqual(equivariant(get("revision")["chosen"]), [[0, 1]])
        scores = [3, 2, 2, 4, -9]
        order = conflict(scores, get("cuts")["rules"])
        self.assertEqual(sorted(order), list(range(5)))
        self.assertEqual([scores[i] for i in order], [4, 3, 2, 2, -9])
        self.assertEqual(
            conflict(scores, {"y": {"lt": False, "eq": False, "gt": True}}),
            [4, 1, 2, 0, 3],
        )
