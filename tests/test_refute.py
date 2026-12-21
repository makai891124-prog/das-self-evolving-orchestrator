from pathlib import Path
import unittest, json
from proofloop.evidence38 import evidence38

P = Path(__file__).resolve().parents[1]


def load(s):
    return json.loads((P / s).read_bytes())


class Reports(unittest.TestCase):
    def test_replication(self):
        self.assertEqual(evidence38(), load("proofloop/evidence38.json"))
        r = load("proofloop/review38.json")
        self.assertEqual(r["rule"], dict(total=1215, positive=106, wrong=0))
        self.assertEqual(r["native"]["combined"]["n"], 2368)
        self.assertEqual(r["mirror"]["combined"]["n"], 1600)
        self.assertEqual(r["pass_all"], all(r["checks"].values()))

    def test_memory_causality(self):
        for tag in ("bits", "cuts", "bbob", "digits"):
            for groups in load(f"proofloop/refute/{tag}.json").values():
                for g in groups:
                    self.assertEqual(len(g["e"]), 4)
                    self.assertEqual(g["alarm"], int(sum(g["seen"]) > 0 >= sum(g["e"])))
                    for r in g["outcomes"]:
                        self.assertTrue(r["memory"] or not r["future"])
                        for k, action in g["controls"].items():
                            self.assertEqual(
                                r["control"][k], (g["move"] - action) * r["pair"]
                            )

    def test_updates(self):
        heads = load("proofloop/refute/heads.json")
        self.assertEqual([a["head"]["seen"] for a in heads], [488, 976, 1464, 1952])
        self.assertEqual(len(load("proofloop/refute/appeals.json")["conflicts"]), 1)

    def test_shared_terminal(self):
        for k in [334, 336, 341]:
            b = load(f"horizon10/bound{k}.json")
            self.assertEqual(
                [b["size"], b["clean4"], len(b["impossible5"])], [8400, 9, 9]
            )
            w = load(f"horizon10/robust{k}.json")
            self.assertEqual(w["already_constant"], 52)
            self.assertEqual(len(w["rows"]), 5)
            for d in w["rows"].values():
                self.assertEqual((d["clean"]["depth"], d["robust"]["depth"]), (3, 6))
