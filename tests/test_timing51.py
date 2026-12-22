"""Paid prefixes, landing points, timing falsification and boundary witnesses."""

from proofloop.recall44 import archived as archived
from proofloop import review51 as r, falsify51 as audit, reverse51 as reverse
from copy import deepcopy
import unittest

t = r.t
u = reverse.u


class Timing51(unittest.TestCase):
    def test_receipts(self):
        for home in (t.HOME, u.HOME):
            q = r.review(home, True)
            self.assertEqual(q, t.read(home / "results.json"))
            self.assertFalse(q["promote"])
        self.assertEqual(u.seal(), t.read(u.HOME / "seal.json"))
        self.assertEqual(audit.run(), r.read(r.ROOT / "falsify51.json"))

    def test_previous_action_still_reachable(self):
        rows = 0
        for home in (t.HOME, u.HOME):
            for z in r.load(home):
                y = z["y"]
                m = z["alias"]
                self.assertGreaterEqual(min(z["stage"]), min(y[:7] + z["old"]))
                # Equivalent final points, even when the high-level action differs.
                strict = 12 if z["stage"][1] < z["initial"] else 10
                self.assertEqual(m[11], m[3 + strict])
                self.assertEqual(y[8], y[strict])
                rows += 1
        self.assertEqual(rows, 9744)

    def test_no_unobserved_score_in_candidates(self):
        _, tape = next(t.b.w.episodes(t.HISTORY[0], "bits", 0))
        ctx = t.prefix(tape, 0)
        probe, saved, walk = reverse.precommit(ctx)
        self.assertNotIn(probe, (saved, walk))
        for q in (1e6, -1e6):
            pts, features, _ = t.branch(tape, ctx, (q, probe))
            self.assertEqual((pts[3], pts[5]), (saved, walk))
        self.assertEqual(ctx[-2][1], probe)

    def test_stale_controller_is_rejected(self):
        z = deepcopy(next(iter(r.read(u.HOME / "bits0.json").values()))[0]["main"])
        log = r.read(u.HOME / "models.json")[-1]
        rule = log["models"][log["selected"]]
        r.check(z, rule)
        z["actual"] = (z["actual"] + 1) % 21
        with self.assertRaises(AssertionError):
            r.check(z, rule)

    def test_which_decision_matters(self):
        a = r.read(t.HOME / "results.json")["native"]["main"]
        w = r.read(u.HOME / "results.json")["native"]["main"]
        self.assertEqual(a["swap"]["both"]["expected"], "11/2")
        self.assertEqual(a["swap"]["early"]["expected"], "93/2")
        self.assertEqual(a["swap"]["late"]["expected"], "29/4")
        self.assertEqual(w["swap"]["early"]["variable"], 0)
        self.assertEqual(w["swap"]["late"]["expected"], "-21")
        self.assertEqual(w["vs"]["v50"], [150, 406, 164])

    def test_strict_improvement_and_reversals(self):
        s = r.read(r.ROOT / "falsify51.json")["renew51"]["native"]["main"]["actual"]
        self.assertEqual(s["vs"]["switch_strict"], [0, 718, 2])
        self.assertEqual(s["vs"]["pre_at_probe"], [71, 643, 6])
        self.assertEqual(s["vs"]["walk_at_probe"], [100, 617, 3])
        d = r.read(r.ROOT / "reverse51.json")["native"]["main"]
        self.assertEqual((d["bridges"], d["saved"], d["walk"]), (13, 13, 6))
        rows = [z for z in r.load(u.HOME) if z["id"] in d["witnesses"]]
        self.assertEqual(len(rows), 13)
        self.assertTrue(all(z["y"][10] < min(z["old"] + z["y"][:7]) for z in rows))
        self.assertEqual(sum(z["y"][10] == z["y"][z["actual"]] for z in rows), 12)
