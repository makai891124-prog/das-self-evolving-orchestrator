from pathlib import Path
from importlib.util import find_spec
from collections import Counter
import unittest
from proofloop.frame_summary import run, read, P, TAGS


class Evidence(unittest.TestCase):
    def test_generations(self):
        d = P / "frames"
        keys = "advice code revise search validator roles display".split()
        self.assertEqual(sum(len(read(d / (k + ".json"))) for k in keys), 60)
        self.assertEqual(
            read(d / "orientation.json")["selected"]["columns"], [1, 0, 2, 3, 5, 4]
        )
        self.assertEqual(read(d / "composition.json")["chosen"], "sorted")
        self.assertEqual(read(d / "dimensions.json")["failed"], 154)

    def test_record_accounting(self):
        d = run()["all"]
        self.assertEqual(d["n"], 2304)
        self.assertEqual(d["current"]["v31"], [16, 60, 2228])
        for k in (
            "positive_action",
            "negative_action",
            "curved_action",
            "display_action",
            "admitted_rival",
            "admitted_unmatched",
        ):
            self.assertEqual(d["audit"].get(k, 0), 0)
        self.assertEqual(d["audit"]["rival_only"], 1729)
        for k in TAGS:
            data = read(P / "frames" / (k + ".json"))
            for panel in data.values():
                rows = panel["records"]
                for h in [0, 1, 2, 4]:
                    for name, triple in panel["all"][str(h)].items():
                        count = Counter(
                            r["extra" if h and not r["round"] % h else "delta"][name]
                            for r in rows
                        )
                        self.assertEqual(triple, [count[1], count[-1], count[0]])
        r = sum(
            (
                Counter(block)
                for k in TAGS
                for block in read(P / ("loss32_" + k + ".json")).values()
            ),
            Counter(),
        )
        self.assertEqual((r["quantized_path"], r["exact_path"]), (1074, 0))

    def test_sensor(self):
        for d in read(P.parent / "horizon10" / "alignment.json").values():
            self.assertEqual(sum(d["counts"]["swap"].values()), 8400)
            self.assertEqual(d["counts"]["32"]["action"], 3548)
            w = d["witnesses"]["32_contrast"]
            self.assertLess(len(set(w["y"])), len(set(w["z"])))

    @unittest.skipUnless(
        all(
            find_spec(m) for m in ["ioh", "numpy", "scipy", "sklearn", "networkx", "z3"]
        ),
        "optional dependencies",
    )
    def test_invariances(self):
        from proofloop.frames.bench import strategies, act, gate, lock, ROOT32, PANELS

        self.assertEqual(set(PANELS), set(TAGS))
        self.assertEqual(lock(), read(ROOT32 / "freeze.json"))
        z = [5, 4, 7, 2, 1, 4, 4, 7, 0, 3, 9, 6, 2, 1, 6]
        m = strategies()["learned"]
        self.assertEqual(act(m, z), act(m, [v**3 + 777 for v in z[:-1][::-1] + z[-1:]]))
        self.assertFalse(gate(1, 1, 8, 1, 18, 18))
        self.assertFalse(gate(-11, -10, 7, 8, 18, 36))
        self.assertTrue(gate(-11, -10, 14, 9, 36, 18))
