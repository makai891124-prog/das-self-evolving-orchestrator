/- Arithmetic only. The observations are inputs, not kernel-certified measurements. -/
namespace Cost
def wins (damage saved fee : Nat) : Prop := damage < saved * fee
theorem monotone {d s p q : Nat} (h : wins d s p) (hp : p ≤ q) :
    wins d s q :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left s hp)
theorem unchanged {p n d : Nat} (h : d ≤ n) :
    ¬ (n + p < d + p) :=
  Nat.not_lt_of_ge (Nat.add_le_add_right h p)
theorem boundary (p : Nat) : wins 467727 1359 p ↔ 345 ≤ p := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun hp =>
      (Nat.not_lt_of_ge (Nat.le_trans
        (Nat.mul_le_mul_left 1359 (show p ≤ 344 from Nat.le_of_lt_succ hp))
        (by decide : 1359 * 344 ≤ 467727))) h
  · intro hp
    exact monotone (show 467727 < 1359 * 345 by decide) hp
theorem signed : 51705 + 133965 = (185670 : Nat) := by decide
#print axioms monotone
#print axioms unchanged
#print axioms boundary
#print axioms signed
end Cost
