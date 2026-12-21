/- Equal-frequency comparisons in a paired tool intervention.
   Arithmetic statements only. No claim about empirical superiority. -/
namespace Matched
def expense (a b u v : Nat) := a + u + (b + v)
theorem aggregate (a b u v : Nat) :
    expense a b u v = a + b + (u + v) :=
  (Nat.add_assoc (a + u) b v).symm.trans
    ((congrArg (fun t => t + v)
      ((Nat.add_assoc a u b).trans
        ((congrArg (fun t => a + t) (Nat.add_comm u b)).trans
           (Nat.add_assoc a b u).symm))).trans (Nat.add_assoc (a + b) u v))
theorem cancel {a b : Nat} : ∀ p : Nat, a + p ≤ b + p → a ≤ b
| 0, h => h
| p+1, h => cancel p (Nat.le_of_succ_le_succ h)
theorem equalFees {a b c d u v : Nat} :
    expense a b u v ≤ expense c d v u ↔ a + b ≤ c + d := by
  have h : expense c d v u = c + d + (u + v) :=
    (aggregate c d v u).trans (congrArg (fun k => c + d + k) (Nat.add_comm v u))
  exact ⟨fun e => cancel (u+v)
     (Nat.le_trans (Nat.le_of_eq (aggregate a b u v).symm)
       (Nat.le_trans e (Nat.le_of_eq h))),
     fun e => Nat.le_trans (Nat.le_of_eq (aggregate a b u v))
       (Nat.le_trans (Nat.add_le_add_right e (u+v)) (Nat.le_of_eq h.symm))⟩
theorem selectionWarning :
    (1 : Nat) < 2 ∧ 2 + 0 < 1 + 3 := by decide
#print axioms aggregate
#print axioms cancel
#print axioms equalFees
#print axioms selectionWarning
end Matched
