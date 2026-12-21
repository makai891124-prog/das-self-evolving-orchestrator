import unittest
from proofloop.renew_service import Session, DESIGNS, e, MUTANT


class Runtime(unittest.TestCase):
    def test_reissue_keeps_distinct_balances(self):
        source, k, _ = DESIGNS[4]
        key = (source, source, k)
        event = (0, [e.Event(i, 2 * i, 0, 0, 0, 0, 0, 0) for i in range(7)])
        old = (0, 0, 0, 0, 2, 2, 1, 1, 0)
        for mode in ("eager", "guards", "trace", "combined", "full"):
            task = Session(mode, ("job",), key, old, (7, 9, 0))
            self.assertEqual(task.status(), "confirmed")
            self.assertEqual(task.change(("job",), key, (0,) * 9), "pending")
            self.assertEqual(task.pay(event), ("refuted", (6, 9, 2), (1, 1)))
            self.assertEqual(task.change(("job",), key, old), "refuted")
            self.assertTrue(task.settled)
            self.assertEqual(task.balance, (6, 9, 2))
            self.assertEqual(
                task.change(("job",), (source, MUTANT, k), old), "different"
            )
            with self.assertRaises(ValueError):
                task.pay(event)

    def test_missing_event(self):
        source, k, _ = DESIGNS[4]
        task = Session("guards", (23, True), (source, source, k), (0,) * 9)
        with self.assertRaises(ValueError):
            task.pay((3, []))
        self.assertEqual(task.status(), "different")
