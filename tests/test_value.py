import ast
import inspect
import json
import unittest
from random import Random
from hashlib import sha256
from proofloop.value.train import model, archive, admit, charge, run, HERE, g
from proofloop.value.core import original, point, scale
from proofloop.value.blind import solve, worker, signature
from proofloop.price_transfer import freeze, control


def load(k):
    return json.loads((HERE / (k + ".json")).read_bytes())


class ObservationTests(unittest.TestCase):
    def test_credit(self):
        from proofloop.knowledge_review import decision

        r = decision()
        self.assertEqual(r, load("review"))
        self.assertFalse(any(r["credit"].values()))
        self.assertEqual(
            [v["first_positive_integer_fee"] for v in r["price"].values()], [345, 506]
        )
        for scope in ("transfer", "confirmation"):
            s = load(scope)
            self.assertGreater(s["totals"]["off"][0], s["totals"]["both"][0])

    def test_price(self):
        self.assertEqual(len(g), 47)
        self.assertEqual((sum(v < 0 for v in g), sum(v > 0 for v in g)), (23, 7))
        self.assertEqual(sum(g), -133965)
        self.assertEqual(run(model("price.0"), g, [0] * len(g)), 51705)
        self.assertEqual(charge(model("price.6"), g + [0] * 977, [1] * 1024), -134989)
        with self.assertRaises(ValueError):
            charge(model("price.0"), g, [0] * len(g))
        with self.assertRaises(ValueError):
            charge(model("price.6"), g, [])
        with self.assertRaises(ValueError):
            charge(model("price.6"), [12], [-1])

    def test_replay(self):
        self.assertEqual(len(archive()), 74)
        self.assertEqual(admit(), load("policy")["selected"])
        self.assertEqual(admit()["price"], "price.6")
        self.assertEqual(control()[0], 0)
        self.assertFalse(run(model("worth.10"), [100, -1], [0, 0]))
        self.assertFalse(run(model("worth.10"), [4, 0], [4, 0]))
        self.assertTrue(run(model("worth.10"), [4, 0], [3, 0]))

    def test_predictors(self):
        r = Random(71940)
        for code, fn in [("point.0", original), ("point.10", point)]:
            f = model(code)
            self.assertEqual(
                ast.dump(f),
                ast.dump(
                    ast.parse(
                        inspect.getsource(fn).replace("def original(", "def point(")
                    ).body[0]
                ),
            )
            for _ in range(300):
                x = [r.randrange(1001) for i in range(2)]
                y = [r.randrange(1001) for i in range(2)]
                q = r.randrange(1001)
                self.assertEqual(run(f, x, y, q), fn(x, y, q))
            self.assertEqual(run(f, [3, 3], [20, 4], 1), fn([3, 3], [20, 4], 1))

    def test_freeze(self):
        a, b = load("first_freeze"), load("freeze")
        self.assertEqual(signature(), b)
        self.assertEqual(freeze(), load("second_freeze"))
        self.assertEqual(set(k for k in a if a[k] != b[k]), {"value/corpora.py"})
        old = (
            (HERE / "corpora.py")
            .read_bytes()
            .replace(b"\r\n", b"\n")
            .replace(b"read(16000001)", b"read(8000001)")
            .replace(b"len(data) > 16000000", b"len(data) > 8000000")
        )
        self.assertEqual(a["value/corpora.py"], sha256(old).hexdigest())

    def test_blindness(self):
        rule = load("policy")["high_fee"]
        z = [[i] for i in range(32)]

        def case(y):
            return z, y, list(range(4)), [list(range(32))] * 14, 8

        with worker(rule) as w:
            a = case([0] * 32)
            b = case([0] * 4 + list(range(28)))
            self.assertEqual(solve(w, "prefix", a), solve(w, "prefix", b))
            self.assertEqual(solve(w, "masked", b), list(range(18)))
            self.assertEqual(solve(w, "priced", a), list(range(12)))
            self.assertEqual(solve(w, "off", a)[:5], solve(w, "off", b)[:5])
        self.assertEqual(scale([1, 1, 1]), [0, 0, 0])

    def test_playback(self):
        for k in ["transfer", "confirmation"]:
            data = load(k)
            self.assertEqual(data["episodes"], 384)
            self.assertEqual(sum(data["totals"]["off"][1:]), 18 * 384)
            for name, d in data["contrasts"].items():
                self.assertEqual(d["net"], sum(d["domains"]))
                self.assertEqual(
                    d["net"], d["gross"] - int(name.split("@")[1]) * d["extra"]
                )
                self.assertEqual(d["accepted"], min(d["domains"]) >= 0 and d["net"] > 0)
                self.assertEqual(sum(d[key] for key in ["wins", "losses", "ties"]), 384)
        self.assertEqual(
            load("confirmation")["contrasts"]["high-placebo@500"]["extra"], 0
        )
        self.assertEqual(
            load("transfer")["contrasts"]["high-off@500"]["gross"], -467727
        )
        self.assertEqual(load("transfer")["contrasts"]["high-off@500"]["extra"], -1359)
