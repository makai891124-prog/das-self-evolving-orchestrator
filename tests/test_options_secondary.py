import json
from pathlib import Path
import unittest


def get(k):
    return json.loads(
        (
            Path(__file__).resolve().parents[1] / "proofloop" / (k + "37.json")
        ).read_bytes()
    )


class Supplement(unittest.TestCase):
    def test_label_contexts(self):
        a = get("relabel")["report"]
        b = get("names")["report"]
        self.assertEqual(set(a), set(b))
        self.assertEqual(sum(t["same"] and t["valid"] for t in a.values()), 1)
        self.assertEqual(sum(t["valid"] for t in a.values()), 6)
        for t in b.values():
            x, y = t["picks"]
            self.assertEqual(t["qualified"], x == y and x != "invalid")

    def test_costs(self):
        d = get("decisions")
        self.assertEqual(sum(t["completed_arm_calls"] for t in d.values()), 4752)
        self.assertEqual(d["bits"]["winner"], ["abs", 0])
        self.assertIn("invalid", d["cuts"]["actions"])

    def test_inversion(self):
        data = get("mirror")
        self.assertEqual(sum(len(t["records"]) for t in data.values()), 464)
        for key, block in data.items():
            c = block["counts"]
            if key.startswith("bits"):
                self.assertGreater(c["native"]["abs"][0], c["native"]["abs"][1])
                self.assertLess(c["mirror"]["abs"][0], c["mirror"]["abs"][1])
            else:
                self.assertEqual(c["native"], c["mirror"])
