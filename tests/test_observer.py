"""Tests of causal order, cost accounting, gate falsification and structural aliasing."""
from pathlib import Path
import unittest
import json
from proofloop.observer.induction import advantage,online,get,fit,signals,evaluate_gate
from proofloop.observer.transfer import lock
from proofloop.field.experiment import benchmark


class Observer(unittest.TestCase):
    def test_index(self):
        from proofloop.observer_index import build,widths,audit
        self.assertEqual(widths("theorem name : ∀ h, h = h"),widths("theorem bar : ∀ z, z = z"))
        row=dict(lean_statement="",signature_vector=[0]*7,entry_hash="a",problem_id="one")
        a,b,c=list(build([row,dict(row,outcome="PROVED"),dict(row,problem_id="two")],
                         {"two":"theorem f : ∀ x, x = x"}))
        self.assertEqual(a,b)
        self.assertNotEqual(b["group"],c["group"])
        records=[dict(row,lean_statement=s,outcome=i) for i,s in enumerate(("f x","g x","f x"))]
        issues=audit(records,list(build(records,{})))
        self.assertEqual(issues[0][2],"loss_in_tokenization")
        self.assertEqual(issues[1][2],"same_statement_check_episode")

    def test_replay(self):
        learned=fit()
        self.assertEqual(learned,get("learned.json"))
        self.assertEqual(lock(),get("freeze.json"))
        rows=get("pairs.json")
        self.assertEqual((len(rows),sum(advantage(r)<=-80 for r in rows)),(3159,34))
        self.assertEqual(learned["ledger"]["steps"][-1]["conflicting"],7)
        self.assertFalse(learned["shadow"]["accepted"])

    def test_future_does_not_change_current_action(self):
        l=get("learned.json")
        def predict(seq):
            tr=list(signals(seq,get("programs.json"),l["features"]))
            return list(online(tr,.93,1))
        stream=list(map(advantage,get("pairs.json")[:90]))
        for cut in (1,11,12,13,25,50):
            self.assertEqual(predict(stream)[:cut+1],predict(stream[:cut]+[-120,120])[:cut+1])

    def test_insufficient_certificate(self):
        f=get("learned.json")["expr"]
        self.assertFalse(evaluate_gate(f,[0]*5+[99]))
        self.assertTrue(evaluate_gate(f,[10,10,-1,-1,-1,-1]))
        r=get("blind.json")
        self.assertFalse(r["promote"])
        self.assertTrue(r["batches"]["co2"]["gate"])
        self.assertFalse(r["batches"]["co2"]["beats_controls"])
        for batch in r["batches"].values():
            self.assertEqual(sum(batch["actions"].values()),batch["n"])

    def test_rotation_and_information_budget(self):
        result=benchmark()
        saved=json.loads((Path(__file__).resolve().parents[1]/"proofloop/field/experiment.json").read_text())
        self.assertEqual(result["transport"],saved["transport"])
        for k,row in saved["results"].items():
            self.assertEqual(result["results"][k]["success"],row["success"])
            self.assertAlmostEqual(result["results"][k]["mean"],row["mean"],places=6)

    def test_repair_and_equivalence(self):
        from proofloop.field.heldout import read,signature
        from proofloop.field.repair import gate_check,parse,action
        policy=read("policy.json")
        self.assertEqual(signature(),read("freeze.json"))
        self.assertEqual(policy["labels_wrong"],[0,2])
        self.assertTrue(gate_check(parse(policy["approve"],"approve")))
        self.assertFalse(policy["direct_gate"])
        self.assertTrue(policy["direct_choice"])
        for batch in read("second.json")["batches"].values():
            self.assertFalse(batch["accept"])
            self.assertTrue(batch["same_as_rolling"])
        with self.assertRaises(ValueError):
            action(parse(policy["choose"],"choose"),[[0,10**8,0]])
