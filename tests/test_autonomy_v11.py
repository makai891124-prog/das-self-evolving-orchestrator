import unittest
from proofloop.autonomy import evolve, sieve, vantage


class AutonomyTest(unittest.TestCase):
    def test_model_evidence_and_receipt(self):
        from hashlib import sha256
        from pathlib import Path
        import json
        folder = Path(evolve.__file__).parent
        samples = json.loads((folder/"model_samples.json").read_bytes())
        seeds = json.loads((folder/"seeds.json").read_bytes())
        for name in ("period0","graph0","graphlearn0"):
            self.assertEqual(sha256(samples[name]["untrusted_text"].encode()).hexdigest(),
                             seeds[name]["raw_sha256"])
        receipt = json.loads((folder/"receipt.json").read_bytes())
        for f,digest in receipt["identity"].items():
            if "." in f:
                self.assertEqual(sha256((folder/f).read_bytes().replace(b"\r\n",b"\n")).hexdigest(),digest)
        self.assertEqual(sha256(json.dumps(receipt["report"],sort_keys=True).encode()).hexdigest(),
                         receipt["digest"])
        self.assertEqual(receipt["report"]["graph"]["recovery"]["decision"],"keep_incumbent")
        self.assertIsNone(receipt["report"]["points_confirmed"])

    def test_repair_from_actual_parse_and_exhaustive_masks(self):
        t,term,history = evolve.synthesize()
        self.assertEqual(history[0]['missed_square'],(3,4))
        self.assertEqual([r["useful"] for r in history],[False,True,False])
        for n in range(2,192):
            mask = evolve.compile_mask(t,term,n)
            self.assertEqual(set(i for i,v in enumerate(mask) if v),{i*i%n for i in range(n)})
        for altered in ["pass",evolve.SQUARE.replace("i**2","i**3"),"T=1"*500]:
            with self.assertRaises(ValueError):
                evolve.synthesize(altered)
        with self.assertRaises(ValueError):
            evolve.compile_mask("2",term,7)

    def test_all_compatible_rows_not_just_empty_search(self):
        t,term,_ = evolve.synthesize()
        forms = sieve.clauses()
        self.assertEqual(set(forms),{(1,1,1),(1,-1,-1),(1,1,2),(1,-1,-2)})
        ts = [(0,1),(24,25),(0,25),(3,49),(6,49),(1,4),(2,9),(3,16),(42,121)]
        self.assertTrue(sieve.exact_pair(ts[1],ts[0],forms))
        for m in (2,3,5,7,11,13,19,127):
            mask = evolve.compile_mask(t,term,m)
            cache = sieve.rows(ts,m,mask,forms)
            for i,(p,a) in enumerate(ts):
                for j,(q,b) in enumerate(ts):
                    expected = a*b%m==0 or all(mask[z%m] for z in
                        (a*b+p*b+q*a,a*b-p*b-q*a,a*b+p*b+2*q*a,a*b-p*b-2*q*a))
                    self.assertEqual(bool(cache[i] & (1<<j)),bool(expected))
                    if sieve.exact_pair(ts[i],ts[j],forms):
                        self.assertTrue(expected)

    def test_small_reference_and_direct_hits(self):
        r = sieve.run(3000,[19,31],True)
        self.assertEqual((r["offsets"],r["survivors"][0],r["hits"]),(477,7720,[]))
        self.assertEqual(r["survivors"],sorted(r["survivors"],reverse=True))

    def test_graph_validator_and_search(self):
        table, events = evolve.combine()
        self.assertEqual(table,8)
        self.assertEqual([x["left"] for x in events],[8,4,2,1])
        for grid in evolve.training():
            self.assertEqual(evolve.judge(table,grid),evolve.reference(grid))
        chosen, _ = evolve.evolve_moves(table)
        self.assertEqual(chosen,((0,1),))
        self.assertTrue(evolve.solve(5,5,table,chosen,5)[0])

    def test_budget_and_sign(self):
        from random import Random
        from itertools import combinations
        bank = list(range(9))
        keys = list(combinations(bank,5))
        def query(k):
            return sum(v*v for v in k)
        def attempt(mode):
            return vantage.search(mode,keys[-1],keys,bank,query,75,Random(4))
        self.assertEqual(attempt('local'),attempt('inverted'))
        self.assertLessEqual(len(attempt('peaks')[1]),75)
