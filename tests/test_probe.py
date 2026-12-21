import unittest
from itertools import product
from proofloop.probe.learn import (
    get,
    parse,
    run,
    observe,
    scenario,
    synthetic,
    context,
    draws,
    select,
    MODES,
    CAP,
    N,
)
from proofloop.probe.external import hashes
from proofloop.reobserve.external import load, signature, portfolio
from proofloop.reobserve.sensors import collisions
from proofloop.probe_records import diagnose


class Experiment(unittest.TestCase):
    def test_locks(self):
        self.assertEqual(hashes(), get("lock"))
        self.assertEqual(signature(), load("lock"))
        self.assertEqual(len(get("programs")), 60)
        self.assertEqual(sum(not s for s in get("programs").values()), 4)
        self.assertFalse(get("blind")["promote"])
        self.assertFalse(load("blind")["promote"])

    def test_projections(self):
        self.assertEqual(collisions()["unresolved"], [5])
        a = dict(lean_statement="theorem x : f z", tags=["frozen"], outcome="A")
        b = dict(a, outcome="B", description="other")

        def forbidden(k):
            raise AssertionError("unnecessary reading")

        self.assertFalse(diagnose([a, b], [[0, 1]], forbidden)["full"])
        self.assertEqual(
            diagnose([a, dict(b, tags=["diagnostic-only"])], [[0, 1]], forbidden)[
                "full"
            ][0]["kind"],
            "settings",
        )
        self.assertFalse(
            diagnose(
                [dict(a, lean_statement="", problem_id="a"), b], [[0, 1]], lambda k: ""
            )["full"]
        )

    def test_no_future(self):
        names, models, spec, gate = portfolio()
        c = scenario(synthetic(7), 0, CAP, N)
        Z, y, indices, _, _ = c
        new = y.copy()
        new[:] = new[::-1] * 2
        new[indices] = y[indices]
        new_case = (Z, new, *c[2:])
        self.assertEqual(
            context(c, models, spec["orders"]),
            context(new_case, models, spec["orders"]),
        )
        for key in names:
            method = models.get(key, key)
            ids = draws(c, method)[1]
            self.assertEqual(len(set(ids)), CAP)
            self.assertEqual(ids[:5], draws(new_case, method)[1][:5])
        with self.assertRaises(ValueError):
            observe(parse("def probe(secret): return secret", "probe"), dict(y=[]))

    def test_preference(self):
        _, _, spec, gate = portfolio()
        for vals in product(range(3), repeat=6):
            a, b = vals[:3], vals[3:]
            self.assertIs(
                run(gate, list(a), list(b)),
                all(x <= y for x, y in zip(a, b)) and sum(a) < sum(b),
            )
        self.assertFalse(run(gate, [0, 9, 9, 9], [100, 1, 1, 1]))
        self.assertTrue(run(gate, [1, 2, 3], [1, 2, 4]))

    def test_valid_interventions(self):
        spec = get("learned")
        for sequence in spec["orders"].values():
            for length, p in enumerate(sequence, 4):
                self.assertEqual(sorted(p), list(range(length)))
        self.assertIn("intervene.8", spec["orders"])
        self.assertIn("change", load("selection")["best"]["all"]["tree"]["field"])

    def test_replication_accounting(self):
        cases = list(load("replication").values())
        self.assertEqual(sum(r["trials"] for r in cases), 1024)
        for r in cases:
            self.assertEqual(r["switched"] + r["identical"], r["trials"])
            self.assertEqual(sum(r["contrasts"]), r["excess"])
        self.assertGreater(sum(r["excess"] for r in cases), 0)
