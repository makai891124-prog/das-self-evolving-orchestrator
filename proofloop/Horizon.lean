/- A matched comparison has two independent nonnegative counters.
   After the actor and its comparator enter the same absorbing policy,
   any common suffix preserves the sign. An unpaid suffix is unknown. -/
namespace Horizon

theorem cancel {a b : Nat} : ∀ n : Nat, a + n ≤ b + n → a ≤ b
| 0, h => h
| n + 1, h => cancel n (Nat.le_of_succ_le_succ h)

theorem closed (won lost additional : Nat) :
    won + additional ≤ lost + additional ↔ won ≤ lost :=
  ⟨cancel additional, fun h => Nat.add_le_add_right h _⟩

theorem ambiguous (won lost : Nat) :
    ∃ a b : Nat, won + a > lost ∧ won < lost + b := by
  refine ⟨lost + 1, won + 1, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self lost) (Nat.le_add_left _ _)
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self won) (Nat.le_add_left _ _)

theorem irreversible (spent future : Nat) : spent ≤ spent + future :=
  Nat.le_add_right _ _

theorem payback (gain debt benefit miss : Nat)
    (h : gain < debt) (p : debt + miss ≤ gain + benefit) : miss < benefit := by
  apply Nat.lt_of_not_ge
  intro h'
  exact (Nat.not_lt_of_ge p) (Nat.lt_of_le_of_lt (Nat.add_le_add_left h' gain)
    (Nat.add_lt_add_right h miss))

#print axioms cancel
#print axioms closed
#print axioms ambiguous
#print axioms irreversible
#print axioms payback
end Horizon
