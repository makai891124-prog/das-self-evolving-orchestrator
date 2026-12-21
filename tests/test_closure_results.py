import json
from pathlib import Path
from unittest import TestCase
from collections import Counter
from itertools import combinations


class Checks(TestCase):
    def test_codebook(self):
        root = Path(__file__).resolve().parents[1] / "horizon10"
        data = json.loads((root / "codes.json").read_bytes())
        lower = json.loads((root / "separation.json").read_bytes())
        clique = lower["clique"]
        self.assertEqual(
            set(map(tuple, [v[0] for v in lower["lower"]])),
            set(combinations(clique, 2)),
        )
        self.assertEqual(len(set(data["code"][str(k)] for k in clique)), len(clique))
        self.assertEqual(data["minimum"], len(clique))
        self.assertEqual(len(clique), 7)
        self.assertEqual(sum(data["passed"].values()), 1440)
        for row in json.loads((root / "alphabet.json").read_bytes()).values():
            t = row["totals"]
            self.assertEqual(t["symbols_3"], 3)
            self.assertEqual(t["feedback_helpful"], 432)
            self.assertEqual(t["symbols_2"], 477)

    def test_new_targets(self):
        root = Path(__file__).resolve().parents[1] / "proofloop/closure"
        data = json.loads((root / "menus.json").read_bytes())
        total = Counter()
        for v in data.values():
            total.update(v["stats"])
        self.assertEqual(total["errors"], 0)
        self.assertEqual(total["checks"], 4224)
        self.assertEqual(total["gain"] - total["smaller_regret"], 63)
        n = 0
        for k in ["bbob", "bits", "tables"]:
            tab = json.loads((root / (k + ".json")).read_bytes())
            for off in ["False", "True"]:
                self.assertEqual(tab[off]["effects"]["no_state_changed_points"], 0)
                n += tab[off]["total"]["n"]
        self.assertEqual(n, 1176)
