import unittest
from proofloop.renew.audit import Ticket, identify, contrast
from proofloop.renew.schedule import hit, index
from proofloop.renew.boxes import (
    edit,
    exact,
    read,
    HERE,
    loadbook,
    match,
    widen,
    DESIGNS,
    PRIOR,
    MUTANT,
    MAX,
)


class Renewal(unittest.TestCase):
    def test_history(self):
        rows = read(HERE / "history.json").values()
        for k, n in [
            ("full", 704),
            ("cases", 1008),
            ("old", 0),
            ("interactions_only", 112),
        ]:
            self.assertEqual(sum(z["stats"][k] for z in rows), n)
        for z in rows:
            self.assertEqual(z["changed"][255], z["stats"]["full"])
            self.assertEqual(z["changed"][0], 0)

    def test_proof_replay(self):
        b = loadbook(read(HERE / "model.json")["book"])
        table = index(b)
        for key, gs in b.items():
            for g in gs:
                p = [0] * 9
                for i, a, c in g:
                    p[i] = a
                for j in range(256):
                    q = edit(p, j)
                    self.assertEqual(hit(table, key, q), match(b, key, q))
                    if hit(table, key, q):
                        self.assertTrue(exact(key, q))

    def test_not_simple_timeout(self):
        a = "def use(x,y,a,b,t,d,k): return -1"
        k = (a, a, 2)
        p = (0, 0, 0, 0, 2, 2, 1, 1, 0)
        self.assertTrue(exact(k, edit(p, 16)))
        self.assertTrue(exact(k, edit(p, 64)))
        self.assertFalse(exact(k, edit(p, 80)))
        with self.assertRaises(ValueError):
            loadbook([[k, [[]]]])
        self.assertTrue(exact((a, a, 0), edit(p, 255)))

    def test_prior_does_not_resurrect(self):
        a = "def use(x,y,a,b,t,d,k): return 0"
        k = (a, a, 0)
        p = (0,) * 9
        t = Ticket((23,), a, 0)
        self.assertEqual(t.check((23,), k, p, {}), "rechecked")
        t.record((0, 3, 0))
        t.record((0, -3, 0))
        self.assertEqual(t.check((23,), k, p, {}), "refuted")
        for context, key in [((14,), k), ((23,), (a, MUTANT, 0)), ((23,), (a, a, 1))]:
            t = Ticket((23,), a, 0)
            self.assertEqual(t.check(context, key, p, {}), "different")
            self.assertEqual(t.check((23,), k, p, {}), "different")

    def test_contrast(self):
        self.assertEqual(
            identify()["plans"], {"actor": [-1, 0, 1, 0], "reference": [-1, 1, 0, 0]}
        )
        for item in read(HERE / "audit.json").values():
            z = item["old"]
            self.assertEqual(
                [z[k] for k in ("paid", "masked", "fixed", "witnessed", "gain")],
                [0, 222, 0, 6, 0],
            )

    def test_out_of_range(self):
        t = Ticket((14,), PRIOR[1], 0)
        self.assertEqual(
            t.check((14,), (MUTANT, PRIOR[1], 0), (-1,) * 9, {}), "unknown"
        )
