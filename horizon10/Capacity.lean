/- A local counting obstruction for residual classes. No search code is trusted
   by the theorem. The counts supplied to it are external finite evidence. -/
namespace Capacity

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def cheap (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x ≤ k then 1 + cheap k xs else cheap k xs

theorem floorBound (xs : List Nat) (h : ∀ x, x ∈ xs → 1 ≤ x) (k : Nat) :
    (k+1) * xs.length ≤ sum xs + k * cheap k xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx : 1 ≤ x := h x (.head _)
    have ht := ih (fun y hy => h y (.tail x hy))
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ (k+1), sum, cheap]
    by_cases c : x ≤ k
    · have swap (a b s t : Nat) : a + b + (s + t) = a + s + (b + t) := by
        rw [Nat.add_assoc a b, ← Nat.add_assoc b, Nat.add_comm b s,
            Nat.add_assoc s, ← Nat.add_assoc a s]
      rw [ite_eq_left c, Nat.mul_add, Nat.mul_one, swap x, Nat.add_comm x k]
      exact Nat.add_le_add (Nat.add_le_add_left hx k) ht
    · rw [ite_eq_right c, Nat.add_assoc x]
      exact Nat.add_le_add (Nat.lt_of_not_ge c) ht

theorem impossible (xs : List Nat) (h : ∀ x, x ∈ xs → 1 ≤ x)
    (k available budget : Nat) (cap : cheap k xs ≤ available)
    (gap : budget + k * available < (k+1) * xs.length) : ¬ sum xs ≤ budget := by
  intro fits
  exact Nat.not_le_of_lt gap (Nat.le_trans (floorBound xs h k)
    (Nat.add_le_add fits (Nat.mul_le_mul_left k cap)))

#print axioms Capacity.floorBound
#print axioms Capacity.impossible
end Capacity
