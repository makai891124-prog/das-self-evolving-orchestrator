import unittest
import json
from horizon10.exchanges import ROOT, graph, escapes, components
from horizon10.transport import multiply


class Exchange(unittest.TestCase):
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
