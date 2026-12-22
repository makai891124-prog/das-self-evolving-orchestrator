"""Guard against score leakage, action cloning, selection bias and scope inflation."""

import unittest
from copy import deepcopy
from proofloop.recall44 import archived as archived
from proofloop import credit50 as c
from horizon10 import advance50 as latin

f, r, o = c.f, c.r, c.o


class TestConstruct50(unittest.TestCase):
    def test_both_replays(self):
        for loc in (f.HERE, o.HOME):
            r.check(loc)
            q = r.summary(loc)
            self.assertEqual(q, f.read(loc / "results.json"))
            self.assertFalse(q["pass"])
        self.assertEqual(o.seal(), f.read(o.HOME / "seal.json"))
        self.assertEqual(c.run(), f.read(r.ROOT / "credit50.json"))

    def test_pre_is_blind_to_probe_value(self):
        # Change nothing except the result of the already scheduled purchase.
        _, tape = next(f.b.w.episodes(f.PANEL[0], "bits", 0))
        pay, mid, pts, x, old = f.prefix(tape, 0)
        gene = f.read(f.HERE / "models.json")[-1]["gene"]
        changed = []
        for label in (-1000000, 1000000):
            alt = pay[:-1] + ((label, pay[-1][1]),)
            z = f.alternatives(alt, mid, pts, x, old, gene)[1]
            self.assertTrue({p for _, p in alt}.isdisjoint(z))
            changed.append(z)
        self.assertEqual(changed[0][1:3], changed[1][1:3])
        self.assertNotEqual(changed[0][5], changed[1][5])

    def test_point_aliases_are_binding(self):
        row = deepcopy(next(r.load(o.HOME))["main"])
        row["y"][8] = max(row["y"]) + 1
        with self.assertRaises(AssertionError):
            r.result(row)

    def test_fit_order(self):
        a = f.read(f.HERE / "index.json")
        self.assertEqual(sum(z["n"] for z in a), 3360)
        self.assertEqual([a[i]["champion"] for i in range(3)], [a[0]["champion"]] * 3)
        self.assertNotEqual(a[-1]["champion"], a[0]["champion"])
        fitted = f.read(o.HOME / "models.json")[-1]
        self.assertEqual(fitted["selected"]["rule"], [4, 0, 0, 5])
        self.assertEqual(fitted["next_test"], [30, 1354, 56])
        self.assertTrue(fitted["attacks"]["ties"])

    def test_choice_not_identified_by_gain(self):
        d = f.read(r.ROOT / "credit50.json")
        a = d["construct50"]["native"]["main"]
        z = d["option50"]["native"]["main"]
        self.assertEqual((a["counts"]["same"], a["counts"]["captured"]), (70, 1))
        self.assertEqual((z["counts"]["possible"], z["counts"]["captured"]), (48, 32))
        self.assertEqual(z["vs"]["routing"], [92, 565, 63])
        self.assertEqual(z["vs"]["conditional"], [59, 600, 61])
        self.assertEqual(z["vs"]["paid"], [65, 652, 3])
        self.assertEqual(z["shuffle"]["mean"], "59/2")
        self.assertEqual(z["shuffle"]["tail_ppm"], 553304)
        self.assertEqual(z["counts"]["joint_missed"], 3)

    def test_joint_move(self):
        latin.check_cells()
        self.assertEqual(latin.scores(latin.DATA["start"]), [91, 90, 90])
        self.assertEqual(latin.scores(latin.DATA["end"]), [90, 91, 90])
