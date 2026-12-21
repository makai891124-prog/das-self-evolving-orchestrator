"""Regression checks for the chronology, exact cache and finite action masks."""

import unittest
from unittest.mock import patch
from proofloop.continuations import blind as b, lab
from horizon10.compatible import properties


class Continuations(unittest.TestCase):
    def test_previous(self):
        counts = b.Counter()
        for k in b.TAGS:
            for q in b.read(b.ROOT / ("prior_" + k + ".json")).values():
                counts.update(q["counts"])
        self.assertEqual(
            [
                counts[x]
                for x in (
                    "trials",
                    "affected",
                    "tied",
                    "tie_later_changed",
                    "same_tied_incompatible",
                )
            ],
            [1920, 1012, 598, 231, 17],
        )

    def test_freeze(self):
        self.assertEqual(b.seal(), b.read(b.ROOT / "freeze.json"))
        self.assertTrue(set(b.CITIES).isdisjoint({**b.rt.OTHER, **b.rt.tasks32.FILES}))
        self.assertTrue(set(b.GRAPHS).isdisjoint(b.rt.GRAPHS + b.rt.tasks32.NEW_GRAPHS))

    def test_rank_is_not_a_cache_key(self):
        def fake(f, r, m, shared):
            return [0, m[1], 0, 0]

        with patch.object(lab, "screen", return_value=([[1]], [1])), patch.object(
            lab, "table", side_effect=fake
        ):
            exact = lab.player(None, None)
            a, u = exact([[1], 2])
            c, v = exact([[1], 3])
            self.assertEqual(a, c)
            self.assertNotEqual(u, v)

    def test_future(self):
        r = dict(
            real=True,
            same=[True, True, False],
            same_keys=set(),
            choices=[dict(incompatible=True)],
        )
        evidence = b.audit([r], dict(checks=2, keys=[]))
        self.assertEqual(evidence["wrong"], 1)
        self.assertEqual(evidence["joint_failure"], 1)
        self.assertEqual(evidence["pairs_replayed"], 2)
        self.assertEqual(
            b.contrast([0, 0, 1, 1], [1, 0, 0, 1]),
            dict(
                any_change=True,
                best_changed=False,
                set_changed=True,
                incompatible=False,
            ),
        )

    def test_reviewer(self):
        self.assertTrue(b.ballots([[3, 47, 70], [9, 38, 73]])["reset3"])
        self.assertFalse(any(b.ballots([[0, 0, 20], [0, 0, 20]]).values()))
        z = b.read(b.ROOT / "diagnosis.json")["stress"]
        self.assertTrue(all(v["yes"] == 0 or v["dominated"] > 0 for v in z.values()))

    def test_alphabet(self):
        actual, paired, _, n, m = properties(frozenset([3, 5, 6, 8]))
        self.assertIn(7, paired)
        self.assertNotIn(7, actual)
        self.assertEqual((n, m), (3, 2))

    def test_charges(self):
        rows = [
            dict(
                delta=dict.fromkeys(b.RIVALS, 1),
                restart=dict.fromkeys(b.RIVALS, -1),
                a=0,
                base=0,
                t=i,
            )
            for i in range(4)
        ]
        totals = b.summarize(rows)
        for h in (1, 2, 4):
            for t in range(h):
                self.assertEqual(totals["paid"][f"{h}_{t}"]["near"][1], 4 // h)
        with self.assertRaises(ValueError):
            b.summarize(rows[:-1])
