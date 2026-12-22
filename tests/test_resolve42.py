"""Read-only checks including deliberate corruption of action availability and outcomes."""

import unittest
from copy import deepcopy
from proofloop import review42 as study, retest42 as second


class RevisionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a = study.audit()
        cls.b = second.audit_again()

    def test_independent_digests(self):
        for result, key in [(self.a, "review42"), (self.b, "retest42")]:
            self.assertEqual(result, study.load(study.ROOT / (key + ".json")))
        for d in [study.L, second.B]:
            manifest = study.load(d / "remote.json")
            self.assertEqual(len(manifest), 16)
            self.assertEqual(sum(map(len, manifest.values())), 60)

    def test_targets(self):
        for mode, n in (("native", 1616), ("mirror", 1232)):
            for d in [self.a, self.b]:
                a = d[mode]["all"]
                self.assertEqual(a["n"], n)
                budget = a.get("budget", a.get("calls"))
                self.assertEqual(budget, n // 4 * 234)
                self.assertEqual(sum(q["n"] for q in d[mode]["domains"].values()), n)
                self.assertEqual(len(d[mode]["blocks"]), 4)

    def test_first_rejections(self):
        self.assertFalse(self.a["solver"])
        self.assertTrue(self.a["revision"])
        self.assertFalse(self.a["memory"])
        self.assertEqual(self.a["native"]["all"]["paired"]["rank"], [774, 464, 378])
        self.assertEqual(self.a["mirror"]["all"]["paired"]["single"], [293, 392, 547])
        self.assertTrue(self.a["checks"]["single"]["omit"])
        self.assertFalse(self.a["checks"]["single"]["withdraw"])
        self.assertEqual(self.a["native"]["all"]["missed"], 438)

    def test_minimal_mutations(self):
        r = study.load(study.L / "bits0.json")["0_0_0"][0]
        for key in ("blocked", "alias"):
            bad = deepcopy(r)
            bad["effects"][key] = 55
            with self.assertRaises(AssertionError):
                study.check(bad)
        bad = deepcopy(r)
        bad["laws"][1] = 0
        with self.assertRaises(AssertionError):
            study.check(bad)
        r = study.load(second.B / "iris0.json")["0_1_1"][0]["bare"]
        for key in ("prefix", "bare", "stage"):
            bad = deepcopy(r)
            if key == "prefix":
                bad[key] += 1
            elif key == "bare":
                bad["laws"][0] = 1
            else:
                bad["stages"]["rank"][-1] = 4
            with self.assertRaises(AssertionError):
                second.check_again(bad, True)

    def test_information_and_law(self):
        for mode in ("native", "mirror"):
            z = self.a[mode]["all"]
            self.assertEqual(
                sum(z["altered"]),
                sum(sum(v) for k, v in z["transitions"].items() if k[0] != k[-1]),
            )
            self.assertLessEqual(z["missed"], z["unused"])
            for kind in ("main", "bare"):
                part = self.b[mode]["all"][kind]
                self.assertEqual(sum(part["plans"].values()), z["n"])
                self.assertLessEqual(part["missed"], part["available"])
                for key in study.PRIMARY:
                    self.assertEqual(part["stages"][key][-1], part["paired"][key])
        self.assertEqual(len(self.a["replication"]), 10)
        self.assertEqual(
            study.count(
                (x > 0) - (x < 0)
                for x in map(lambda q: study.net(q["memory"]), self.a["replication"])
            ),
            [4, 5, 1],
        )

    def test_optimizer_memory(self):
        d = study.load(study.L / "revisions.json")
        h = study.load(study.L / "controllers.json")
        for arm in ("transfer", "issue", "full"):
            self.assertEqual(d[arm][0]["before"], study.fingerprint(h["source"][-1]))
            for r, tree in zip(d[arm], h[arm], strict=True):
                self.assertEqual(len(r["checks"]), 4)
                self.assertEqual(r["after"], study.fingerprint(tree))
                if r["edit"] is None:
                    self.assertEqual(r["before"], r["after"])
        events = study.load(study.L / "memory.json")
        self.assertEqual(len(events), 13)
        self.assertEqual(
            study.count(
                e[3]
                for g in events.values()
                for a in g
                for e in a["forecast_and_result"]
            ),
            [199, 116, 301],
        )

    def test_readout_budget(self):
        trust = study.load(second.B / "trust.json")["schedule"]
        self.assertEqual(len(trust), 5)
        self.assertEqual([v["limits"] for v in trust[-1]], [[8, 12], [16, 10]])
        d = study.load(second.B / "thresholds.json")
        self.assertTrue(
            all(len(block) == 36 for panel in d.values() for block in panel)
        )
        for i, picks in enumerate(trust):
            for p, pick in enumerate(picks):
                values = []
                for arm, records in d.items():
                    for j in range(36):
                        z = [
                            sum(v[j]["groups"][f"{m}_{p}"] for v in records[: i + 1])
                            for m in (0, 1)
                        ]
                        values.append((min(z), sum(z), sum(records[0][j]["limits"])))
                self.assertEqual(
                    max(values),
                    (min(pick["net"]), sum(pick["net"]), sum(pick["limits"])),
                )

    def test_catalog(self):
        d = study.load(study.ROOT.parent / "horizon10/catalog42.json")
        for p in d.values():
            self.assertEqual(len(p["incompatible"]), 3)
