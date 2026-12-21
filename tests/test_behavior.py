import unittest
from proofloop.speed35 import *
from proofloop.words35 import exhaustive
from horizon10.info import program, mixture


class Future(unittest.TestCase):
    def test_seals(self):
        self.assertEqual(seal35(), read(ROOT / "freeze.json"))
        self.assertEqual(check35(), read(SRC / "speedseal35.json"))

    def test_invisible_changes(self):
        fn = models("equal")["equal0"]
        self.assertTrue(equal(fn, [2, 4], [2, 4]))
        self.assertFalse(equal(fn, [2, 4], [4, 2]))
        self.assertTrue(equal(models("equal")["equal3"], [2, 4], [4, 2]))

    def test_wrong_adoption(self):
        self.assertTrue(grade(models("grade")["grade1"], [100, 1, 2, 3]))
        self.assertFalse(grade(models("grade")["grade4"], [100, 1, 2, 3]))
        self.assertFalse(grade(models("grade")["grade4"], [100, 0, 3, 3]))

    def test_bad_projection(self):
        source = adapter(v34.rt.Bits(1, 49, 351))
        self.assertIsNone(
            certify(decode("def key(x):\n return [abs(t) for t in x]", "key"), source)
        )
        self.assertFalse(factor(source + "\n    return x"))
        k = table("cuts3", source)
        self.assertEqual(k[0], k[1000])
        self.assertNotEqual(k[0], k[-1])

    def test_key_selection(self):
        self.assertFalse(fit(["raw"], [])["certified"])
        self.assertTrue(fit(["side", "effect"], [])["certified"])

    def test_coverage(self):
        self.assertEqual(len(cover([1, 4, 5])["subset"]), 2)
        self.assertEqual(len(cover([0, 0])["subset"]), 0)

    def test_execution(self):
        loc, w = next(oldcases("bits", Path("."), 0, False, "cuts3"))
        counts, proof = exhaustive(w)
        self.assertEqual(counts["words"], len(actions()) ** (3 - w["pos"]))
        self.assertLessEqual(counts["projected"], counts["memo"])
        u, _ = check_group([(loc, w)], list(actions()), ["side", "effect"], 1)
        self.assertLessEqual(u["generated"]["steps"], u["raw_suffix"]["steps"])

    def test_mixed(self):
        gaps = {i: tuple(int(i == j) for j in range(4)) for i in range(4)}
        self.assertEqual(str(mixture(gaps)[0]), "1/4")

    def test_hidden_world(self):
        f = [(0, 1), (1, 0), (0, 0)]
        self.assertEqual(program([0, 1], [1, 1], [0], f)((0, 1))[0], 1)
        self.assertEqual(program([0, 1], [1, 1], [2], f)((0, 1))[0], 99)
