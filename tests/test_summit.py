from pathlib import Path
from unittest import TestCase
import json
from copy import deepcopy
from proofloop.summit import challenge, diagnose, gate, induce, program, finite
from proofloop.summit.landscape import load_judge,view,search,catalog
from proofloop.summit.reconstruct import recover


class SummitTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy,cls.results=gate.read_data()
        cls.history,cls.counts=recover()
        cls.judge=load_judge(cls.policy["judge"])

    def test_generation_can_be_repeated(self):
        from proofloop.summit.replay import match_rendering
        actual=json.loads(json.dumps(induce.synthesize(induce.sources())))
        self.assertEqual(match_rendering(actual,self.policy["judge"]),self.policy["judge"])
        with self.assertRaises(ValueError):
            match_rendering(dict(actual,program=actual["program"].replace("return True","return False")),
                            self.policy["judge"])
        self.assertEqual(finite.generate(),(gate.ROOT/"Certificates.lean").read_text(encoding="utf8"))

    def test_diagnostics(self):
        expected=json.loads((gate.ROOT/"diagnosis.json").read_bytes())
        self.assertEqual(diagnose.diagnose(self.policy),expected)
        self.assertEqual(self.counts["loss"],39)

    def test_regressions_block_replacement(self):
        self.assertEqual(gate.decide(self.policy,self.results),"fallback")
        altered=deepcopy(self.results)
        a=altered["results"]["trees14"]["old_then_new"]
        a["lost"]+=1
        a["solved"]-=1
        self.assertEqual(gate.decide(self.policy,altered),"keep")
        a["gained"]+=1
        with self.assertRaises(ValueError):
            gate.decide(self.policy,altered)

    def test_real_fallback_and_preservation(self):
        new_gain=next(r for r in self.history if r["outcome"]=="loss" and
                      r["case"] not in self.policy["unrepaired"])
        witness,cost=gate.attempt(new_gain)
        self.assertTrue(witness)
        self.assertLessEqual(cost,2*new_gain["budget"])
        old=next(r for r in self.history if r["case"] in self.policy["lost"])
        self.assertEqual(list(gate.attempt(old)),old["second"])

    def test_generator_handles_single_edge(self):
        only=next(challenge.shapes())
        self.assertEqual(only["edges"],[(0,1)])
        self.assertTrue(list(challenge.samples([only])))
        self.assertFalse(program.run(self.judge[0],[(0,1)],[1]))

    def test_out_of_family(self):
        E=[(0,1),(2,3)]
        stock=program.parse(induce.sources()["verify3"]["text"],"valid")
        with self.assertRaises(IndexError):
            program.run(stock,E,[1,2])
        self.assertFalse(program.run(self.judge[0],E,[1,2]))
        E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
        self.assertTrue(program.run(self.judge[0],E,[1,2,3,4,5,6]))
        for bad in ([1,2,3,4,5,5],[1,2,3,4,5],[2,3,4,5,6,7]):
            self.assertFalse(program.run(self.judge[0],E,bad))

    def test_provenance(self):
        r=next(s for s in self.history if s["case"]=="8.2")
        self.assertEqual(view(self.judge,r["edges"],r["initial"]),(1,[0,2,4]))
        for m in range(7,16):
            for p,_ in catalog(m):
                self.assertEqual(sorted(p),list(range(m)))

    def test_program_limits(self):
        for expr in ("open('x')","globals()","E.__class__","[0] * 1000000","list(range(9000))"):
            with self.assertRaises((KeyError,ValueError)):
                program.run(program.parse("def f(E): return "+expr,"f"),[1,2])
        with self.assertRaises(ValueError):
            program.run(program.parse("def f(E):\n for i in range(370):\n  for j in range(370):\n   n=i+j\n return 0","f"),[])

    def test_control_trajectory(self):
        for k in ("loss","gain","both_pass","both_fail"):
            r=next(s for s in self.history if s["outcome"]==k)
            for kind,old in [("legacy","second"),("shuffle","first")]:
                self.assertEqual(list(search(r,self.judge,kind)),r[old])
