import unittest
from random import Random
from proofloop.observe.trial import worker, advance, pair, lock
from proofloop.observe.features import row_cost, lift, ports, certify
from proofloop.observe.fit import program
from proofloop.observe.journal import HERE, read
from proofloop.observe.gate import synthesize, parse, run, guard
from proofloop.observe_review import review


class TestBudget(unittest.TestCase):
    def test_lock(self):
        self.assertEqual(lock(), read(HERE / "lock.json"))
        doc = read(HERE / "trained.json")
        self.assertEqual([s["domains"] for s in doc["stages"]], [3, 6, 10, 14])
        self.assertEqual(doc["shape"], {"x": 1, "q": 0})
        self.assertEqual(
            len(read(HERE / "programs.json")) + len(read(HERE / "repair.json")), 55
        )

    def test_binding(self):
        code = program("sense0")
        f = parse(code, "sense")
        rng = Random(7164)
        for _ in range(50):
            q = [rng.randrange(101) for _ in range(rng.randrange(1, 22))]
            x = [[rng.randrange(101) for t in q] for n in range(6)]
            y = list(range(6))
            with self.assertRaises((ValueError, IndexError, TypeError)):
                run(f, x, y, q)
            self.assertEqual(certify(code, ports(x, y, q)), {"x": 1, "q": 0})
            for r in x:
                self.assertEqual(run(f, r, None, q), row_cost(r, q))

    def test_counterexamples(self):
        gate = synthesize()
        self.assertEqual(gate, read(HERE / "gate.json"))
        old = parse(program("judge7"), "judge")
        self.assertTrue(run(old, [0], [0], [1], [1]))
        f = parse(gate["text"], "judge")
        self.assertFalse(guard(f, [0], [0], [1], [1]))
        rng = Random(91561)
        for _ in range(180):
            inputs = [
                [rng.randrange(4) for _ in range(rng.randrange(1, 2) + 2)]
                for _ in range(4)
            ]
            x, y, c, d = inputs
            expected = all(a <= b for a, b in zip(x + c, y + d)) and (x + c != y + d)
            self.assertIs(guard(f, *inputs), expected)
            self.assertIs(
                guard(
                    f,
                    *[
                        [v * scale + 3 for v in row[::-1]]
                        for row, scale in zip(inputs, (7, 7, 13, 13))
                    ],
                ),
                expected,
            )
        with self.assertRaises(ValueError):
            guard(f, [1, 2], [1], [1], [1])

    def test_price(self):
        f = parse(program("cost7"), "cost")
        self.assertEqual(run(f, [11] * 15), 0)
        for amount in (1, 8, 51):
            r = [2000 - amount * n for n in range(15)]
            self.assertEqual(run(f, r), amount)
        perm = parse(program("falsify7"), "falsify")
        for y in [[1, 1, 4, 5], [0] * 17, list(range(12))]:
            self.assertEqual(sorted(run(perm, y)), sorted(y))

    def test_equal_budget(self):
        def case(y):
            return (
                [[i * 10] for i in range(30)],
                y,
                [0, 1, 2, 3],
                [list(range(30))] * 14,
                8,
            )

        a = case([0] * 4 + list(range(26)))
        b = case([0] * 4 + list(range(26))[::-1])
        with worker() as (send, sign):
            for mode in ("prefix", "blind"):
                self.assertEqual(
                    advance(send, a, mode, a[2], 15), advance(send, b, mode, b[2], 15)
                )
            self.assertEqual(
                advance(send, a, "final", a[2], 5), advance(send, b, "final", b[2], 5)
            )
            rows, _ = pair(send, sign, [a, b])
            for row in rows:
                self.assertEqual(row["learned"][:12], row["swap"][:12])
                self.assertEqual(row["final"][:12], row["learned"][:12])
            for k in rows[0]:
                self.assertEqual(sum(len(r[k]) for r in rows), 30)

    def test_governance(self):
        verdict = review()
        self.assertEqual(verdict, read(HERE / "review.json"))
        self.assertEqual(verdict["domain_count"], 14)
        self.assertFalse(any(verdict["claims"].values()))
        self.assertTrue(verdict["comparisons"]["learned-swap"]["reversal"])
        for k in ["r", "p"]:
            receipt = read(HERE / (k + ".json"))
            self.assertTrue(
                all(cost == 5760 for loss, cost in receipt["totals"].values())
            )
            for v in receipt["contrasts"].values():
                self.assertEqual(sum(v["blocks"]), 192)
                self.assertEqual(sum(v["domains"]), v["net"])
                self.assertEqual(sum(v["by_direction"]), v["net"])
                self.assertEqual(v["accepted"], v["net"] > 0 and min(v["domains"]) >= 0)
