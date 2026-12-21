/- Smaller regret is better. Unknown tails are only bounded, not imputed.
   Strict comparison requires the winner's worst case to beat its rival's best.
   These statements do not assert that the width is tight for a given solver. -/
namespace Missing

def Robust (a b m : Nat) : Prop :=
  ∀ x y : Nat, x ≤ m → y ≤ m → a + x < b + y

theorem endpoints (a b m : Nat) : Robust a b m ↔ a + m < b := by
  constructor
  · intro h
    exact h m 0 (Nat.le_refl m) (Nat.zero_le m)
  · intro h x y hx _
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hx a)
      (Nat.lt_of_lt_of_le h (Nat.le_add_right b y))

theorem reversals {a b m : Nat} (h : a < b) (k : b < a + m) :
    (∃ x y : Nat, x ≤ m ∧ y ≤ m ∧ a + x < b + y) ∧
    (∃ x y : Nat, x ≤ m ∧ y ≤ m ∧ b + y < a + x) :=
  ⟨⟨0,0,Nat.zero_le m,Nat.zero_le m,h⟩,
   ⟨m,0,Nat.le_refl m,Nat.zero_le m,k⟩⟩

theorem complete (a b : Nat) : Robust a b 0 ↔ a < b := endpoints a b 0

theorem votesFail (d : Nat) : d + 1 + 1 < d + 3 := Nat.lt_succ_self (d + 2)

#print axioms endpoints
#print axioms reversals
#print axioms complete
#print axioms votesFail
end Missing
