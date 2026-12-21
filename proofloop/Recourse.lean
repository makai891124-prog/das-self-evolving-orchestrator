/- A shared query ledger and the cost of diverting future work.
   Lower terminal losses are better. The second outcome at six calls is
   evaluated with the same later policy as its short run. -/
namespace Recourse

theorem conserve (p q m rest : Nat) (h : m + rest = q) :
    (p + m) + rest = p + q :=
  (Nat.add_assoc p m rest).trans (congrArg (fun t => p + t) h)

theorem shift (a b x : Nat) : (a + x) + b = a + b + x :=
  (Nat.add_assoc a x b).trans
    ((congrArg (fun t => a + t) (Nat.add_comm x b)).trans (Nat.add_assoc a b x).symm)

theorem cancel {a b : Nat} : ∀ n : Nat, a + n ≤ b + n → a ≤ b
| 0, h => h
| n + 1, h => cancel n (Nat.le_of_succ_le_succ h)

theorem breakEven (early later recovered missing : Nat) :
    early + (later + missing) ≤ (early + recovered) + later ↔ missing ≤ recovered := by
  have a := ((Nat.add_assoc early later missing).symm).trans
    (Nat.add_comm (early + later) missing)
  have b := (shift early later recovered).trans (Nat.add_comm (early + later) recovered)
  exact ⟨fun h => cancel (early+later)
    (Nat.le_trans (Nat.le_of_eq a.symm) (Nat.le_trans h (Nat.le_of_eq b))),
    fun h => Nat.le_trans (Nat.le_of_eq a)
     (Nat.le_trans (Nat.add_le_add_right h (early+later)) (Nat.le_of_eq b.symm))⟩

theorem strictLoss (early later recovered missing : Nat) (h : recovered < missing) :
    (early + recovered) + later < early + (later + missing) := by
  rw [← Nat.add_assoc early later missing, shift early later recovered]
  exact Nat.add_lt_add_left h _

#print axioms conserve
#print axioms shift
#print axioms cancel
#print axioms breakEven
#print axioms strictLoss
end Recourse
