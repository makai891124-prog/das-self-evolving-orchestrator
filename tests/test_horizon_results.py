"""Check published rejected claims without the inference stack."""

import unittest
from proofloop.horizon_confirm import digest, read, ROOT


class Outcomes(unittest.TestCase):
    def test_reassessment(self):
        self.assertEqual(digest(), read(ROOT / "second_lock.json"))
        d = read(ROOT / "confirmation.json")
        refit = d["refit"]
        self.assertEqual(refit["trace"][336], [2, [0, 0, 0], [-1, -1, 1]])
        self.assertEqual((refit["right"], refit["wrong"]), (55, 1))
        self.assertEqual(d["selected_refit"]["settled"], 0)
        self.assertEqual(d["closed"]["settled"], 216)
        for (t, p, end), (u, _) in zip(refit["trace"], d["closed"]["trace"]):
            if t:
                self.assertEqual(p == end, u is not None and u <= t)

    def test_later_opportunity(self):
        for key in ("r", "p", "d", "confirmation"):
            d = read(ROOT / (key + ".json"))
            self.assertEqual(len(d["donors"]), 192)
            for _, saved, missing, change, net in d["donors"]:
                self.assertEqual(net, saved - missing + change)
                self.assertLess(net, 0)
            for limit, modes in d["tests"].items():
                for info in modes["off"].values():
                    for r in info["paths"] + info["reverse"]:
                        self.assertEqual(r["tools"], 0)
                        self.assertEqual(sum(r["g"]), info["base"]["loss"] - r["loss"])
                        self.assertEqual(
                            sum(r["c"]), r["cycles"] - info["base"]["cycles"]
                        )
                        self.assertEqual(
                            r["totals"]["information"], r["blank"] - r["loss"]
                        )
                        if limit == "calls":
                            self.assertEqual(r["calls"], 2304)
                        else:
                            bound = sum(
                                384 * t["actions"]["field4"][2]
                                for t in d["telemetry"].values()
                            )
                            self.assertLessEqual(r["cycles"], bound)
