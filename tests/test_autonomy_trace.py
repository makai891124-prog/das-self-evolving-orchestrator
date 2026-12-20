from pathlib import Path
import json
import sys
import unittest

import networkx as nx

from proofloop.autonomy import curriculum, route, trace_search, transfer


class TraceTests(unittest.TestCase):
    def test_reproduce_tie_and_escalation(self):
        here = Path(trace_search.__file__).parent
        first = trace_search.learn()
        self.assertEqual(json.loads(json.dumps(first)),json.loads((here/"trace_frozen.json").read_bytes()))
        self.assertEqual(json.loads(json.dumps(curriculum.promote(first))),transfer.freeze())

    def test_observation_restores_profiler(self):
        before = sys.getprofile()
        g = [[1,2],[3,4]]
        trace_search.snapshot(g)
        self.assertIs(before,sys.getprofile())
        with self.assertRaises(ValueError):
            trace_search.distil([g,g])

    def test_checker_rejects_counterfeit(self):
        g = nx.path_graph(4)
        self.assertTrue(transfer.check(g,[1,3,2]))
        for bad in ([1,1,2],[1,2,3],[0,3,2],[1,3],[1,3,2,4],[True,3,2]):
            self.assertFalse(transfer.check(g,bad))
        g.add_node(99)
        g.add_node(100)
        self.assertFalse(transfer.check(g,[1,3,2]))

    def test_support_and_budget(self):
        rep = transfer.freeze()["expression"]
        with self.assertRaises(ValueError):
            trace_search.attempt([[1,2],[3,3]],rep,"swap",6,10,2)
        for seed in range(12):
            g = nx.path_graph(8)
            start,idx = transfer.grid(g,seed)
            for rule in range(8):
                witness,cost = trace_search.attempt(start,rep,"swap",rule,15,seed)
                self.assertLessEqual(cost,15)
                if witness is not None:
                    labels = [witness[i][j] for u,v in g.edges() for i,j in (idx[frozenset((u,v))],)]
                    self.assertTrue(transfer.check(g,labels))

    def test_public_witnesses(self):
        here = Path(trace_search.__file__).parent
        from hashlib import sha256
        records = json.loads((here/"edge-labels.json").read_bytes())
        expected = json.loads((here/"transfer.json").read_bytes())
        self.assertEqual(sha256(json.dumps(records,sort_keys=True).encode()).hexdigest(),expected["sha256"])
        for group,ident,g in transfer.sources():
            key = group+"/"+ident
            if key in records:
                self.assertTrue(transfer.check(g,records.pop(key)))
        self.assertFalse(records)

    def test_routing_uses_both_cost_and_coverage(self):
        shape = (3,4,10)
        self.assertEqual(route.route(shape,[(shape,(4,0,-4))]),0)
        self.assertEqual(route.route(shape,[(shape,(4,-1,-4))]),1)
