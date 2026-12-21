import unittest
import json
from horizon10.exchanges import ROOT, graph, escapes, components
from horizon10.transport import multiply


class Exchange(unittest.TestCase):
    def test_horizons(self):
        panels = json.loads((ROOT / "recourse.json").read_bytes())
        self.assertEqual(len(panels), 3)
        for case in panels.values():
            self.assertEqual(*case["best"])
            a, b, c = [case["times"][str(t)] for t in (1, 2, 3)]
            self.assertEqual(
                [2165 - d["same_start"]["0"] for d in (a, b, c)], [825, 419, 0]
            )
            self.assertEqual(
                b["move"],
                {"(1, 1)": 395, "(2, 2)": 14, "(1, 0)": 8, "(2, 1)": 1, "(2, 0)": 1},
            )
            self.assertEqual(sum(b["paid"].values()), 419)
            self.assertEqual(b["paid"]["(1, 1)"], 5)
            self.assertEqual(b["adaptive"][0][1], b["adaptive"][0][2])
            self.assertNotEqual(b["adaptive"][1][1], b["adaptive"][1][2])

    def test_shared(self):
        F = [[0, 1], [1, 2], [1, 2]]
        self.assertEqual(multiply([1, 2, 3], F), [3, 13, 10])
        G = graph(4, F)
        self.assertEqual(len(components(G)), 2)
        self.assertEqual(escapes(G, [8, 2, 7, 5]), ([0, 1, 2, -1], [8, 2, 2, -1]))

    def test_obstructions(self):
        e = json.loads((ROOT / "exchanges.json").read_bytes())
        w = json.loads((ROOT / "thaw.json").read_bytes())
        t = json.loads((ROOT / "transport.json").read_bytes())
        self.assertEqual(len(e), 7)
        self.assertEqual(sum(e["AB"]["moves"]["2"]["components"].values()), 4)
        for i, row in t.items():
            z = e[i]["moves"]
            self.assertEqual(e[i]["n"], 8400)
            self.assertEqual(z["2"]["cross"], 0)
            self.assertEqual(z["2"]["components"], {"3768": 1, "4632": 1})
            self.assertEqual(z["3"]["components"], {"8400": 1})
            self.assertEqual(z["3"]["depth"], {"0": 8397, "1": 2})
            self.assertEqual(row["same_scores"], 2165)
            self.assertEqual(t[str(row["twin"])]["twin"], int(i))
            self.assertEqual(row["levels"]["3"]["snapshots"][2]["support"], 8400)
            self.assertEqual(row["levels"]["2"]["snapshots"][-1]["support"], 4632)
            by_id = {item["i"]: item for item in w[i]}
            for v in row["levels"]["3"]["escapes"]:
                self.assertEqual(v["scores"][-1], 285)
                self.assertEqual(min(v["scores"]), v["scores"][0] - 1)
                c = by_id[v["vertices"][0]]
                self.assertEqual(max(h["gain"] for h in c["best"].values()), -1)
