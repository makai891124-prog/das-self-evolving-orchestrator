from pathlib import Path
import json, unittest
from importlib.util import find_spec

D = Path(__file__).resolve().parents[1] / "proofloop" / "lifetimes"


def read30(name):
    return json.loads((D / (name + ".json")).read_bytes())


class Evidence(unittest.TestCase):
    def test_disjoint_scores(self):
        reports = [
            read30(k)[off]
            for k in ("tables", "bbob", "bits")
            for off in ("False", "True")
        ]
        self.assertEqual(sum(r["total"]["n"] for r in reports), 896)
        self.assertEqual(
            sum(r["effects"]["inspection"]["states"] for r in reports), 16128
        )
        for r in reports:
            e = r["effects"]["inspection"]
            self.assertEqual(e["inferred_reject_good"] + e["inferred_accept_bad"], 0)
        self.assertEqual(sum(r["temporal"]["total"]["n"] for r in reports), 560)
        self.assertEqual(
            sum(
                r["temporal"]["segments"]["change"]["new_vs"]["cold"][1]
                for r in reports
            ),
            26,
        )

    def test_no_hidden_label(self):
        r = read30("pairs/relearned")
        self.assertEqual(len(r["hypotheses"]), 160)
        self.assertEqual(r["rows"], 560)
        self.assertEqual(r["selected"]["cut"], 6)
        self.assertEqual(r["selected"]["test"], "j1")

    @unittest.skipUnless(
        all(find_spec(p) for p in ["ioh", "numpy", "sklearn", "scipy", "z3"]),
        "optional experiment dependencies",
    )
    def test_common_inputs(self):
        from proofloop.lifetime_pairs import blocks, keyset

        self.assertEqual(keyset(), read30("pairs/next_lock"))
        for tag in ("bits", "bbob"):
            for k, (prior, left, right) in blocks(tag, {}, False):
                self.assertEqual(left[4], right[4])
                self.assertNotEqual(left[4], prior[4])
                self.assertIsNot(left[3], right[3])
                self.assertEqual(
                    left[3].problem.meta_data.instance,
                    prior[3].problem.meta_data.instance,
                )
                self.assertNotEqual(
                    left[3].problem.meta_data.instance,
                    right[3].problem.meta_data.instance,
                )
