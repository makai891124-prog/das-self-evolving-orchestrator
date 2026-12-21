import unittest
from itertools import product
from proofloop.eligibility.blind import R, P, seal, collection
from proofloop.eligibility.learn import eligible, intervention, HERE, read, veto
from proofloop.eligibility.refute import judge


class TestEligibility(unittest.TestCase):
    def test_final_predictions(self):
        from proofloop.eligibility_confirm import digest

        self.assertEqual(digest(), read(HERE / "final_lock.json"))
        prior = read(HERE / "forecast.json")
        actual = read(HERE / "final.json")
        self.assertEqual(len(prior["predictions"]), 31)
        for k, expected in actual["verdict"].items():
            good = bad = defer = 0
            for p in prior["predictions"]:
                if not p["decisions"][k]:
                    defer += 1
                    continue
                g = actual["tests"][p["row"]]["effects"][p["control"]]["gain"]
                good += int(sum(g) > 0)
                bad += int(sum(g) <= 0)
            self.assertEqual(expected, [good - bad, good, bad, defer])

    def test_quota(self):
        for k, d in read(HERE / "sensitivity.json").items():
            receipt = read(HERE / (k + ".json"))
            self.assertEqual(
                sum(d["switch_counts"]), receipt["censor"]["knn"]["routes"]
            )
            self.assertEqual(receipt["censor"]["total"], 384)
            self.assertEqual(d["frequency_matched"][1], 384 * 31)

    def test_lock(self):
        self.assertEqual(seal(), read(HERE / "lock.json"))
        self.assertEqual(collection(), read(HERE / "folds.json"))
        self.assertEqual(len(set(R) | set(P)), 12)

    def test_counterexamples(self):
        trained = read(HERE / "trained.json")
        rev = read(HERE / "refuted.json")
        for v in rev["witnesses"]:
            self.assertFalse(veto(trained["stages"][-1]["rules"]["veto"], v))
            self.assertLessEqual(sum(v), 0)
            self.assertTrue(judge(rev["selected"]["text"], v))
        self.assertTrue(rev["witnesses"])

    def test_other_inputs_and_censoring(self):
        rule = read(HERE / "trained.json")["relation"]
        a = [217, -1, 90, 998, 18, 18, 2, 17551, 7]
        for plan, paid, mask in product((10, 16, 18, 21), (9, 17, 18, 19), range(16)):
            b = [v + ((mask >> j) & 1) for j, v in enumerate(a[:4])] + [
                plan,
                paid,
                72,
                0,
                85,
            ]
            expected = mask == 0 and paid == plan == 18
            self.assertEqual(eligible(rule, a, b), expected)
            self.assertEqual(eligible(rule, b, a), expected)
            self.assertEqual(eligible(rule, b, b), paid == plan == 18)

    def test_replacement(self):
        r = dict(choices=dict(on="field0", off="field4"))
        self.assertEqual(intervention(r, ["knn", "field10"]), "field0")
        self.assertEqual(intervention(r, ["field0", "off"]), "field4")
        self.assertEqual(intervention(r, ["all", "off"]), "field4")

    def test_past_scope(self):
        m = read(HERE / "predictions.json")["missing"]
        self.assertEqual((m["knn"]["routes"], m["knn"]["net"]), (594, -106967))
        self.assertLess(m["interval"][0], 0)
        self.assertGreater(m["interval"][1], 0)
        self.assertLess(m["exposed"], m["total"])
        self.assertEqual(sum(x[2] for x in m["domains"].values()), m["restored"])
