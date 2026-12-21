import importlib.util, unittest


@unittest.skipUnless(importlib.util.find_spec("z3"), "z3-solver")
class VerificationEvents(unittest.TestCase):
    def test_out_of_contract(self):
        from proofloop.refine_runtime import Ledger
        from proofloop.refine.engine import e, SOURCES

        s = SOURCES[1]
        p = (0, 1, 1, 0, 1, 1, 0, 0, 0)
        ticket = Ledger((23, True), (s, s, 1), p)
        block = [e.Event(i, i, 0, 0, 1, 0, 0, 1) for i in range(7)]
        with self.assertRaises(ValueError):
            ticket.accept((0, block))
        self.assertEqual(ticket.status(), "different")

    def test_irreversible(self):
        from proofloop.refine_runtime import Ledger
        from proofloop.refine.engine import e, SOURCES

        s = SOURCES[1]
        task = Ledger(("fixed",), (s, s, 1), (0,) * 9)
        block = [e.Event(i, i, 0, 0, 0, 0, i, 6 - i) for i in range(7)]
        self.assertEqual(task.accept((0, block))[0], "refuted")
        self.assertEqual(
            task.replace(("fixed",), (s, s, 1), (0, 0, 0, 0, 2, 2, 1, 1, 0)), "refuted"
        )
        self.assertTrue(task.fixed)
        self.assertEqual(task.replace(("new",), (s, s, 1), (0,) * 9), "different")

    def test_boundary(self):
        from proofloop.refine_runtime import frontier

        a = frontier(
            dict(
                proof_start=[40],
                batches={
                    "a": {"walk": [33], "Y": [13]},
                    "b": {"walk": [13], "Y": [14]},
                },
            )
        )
        self.assertEqual(a["a"]["first_profitable_repeat"], 3)
        self.assertIsNone(a["b"]["first_profitable_repeat"])
