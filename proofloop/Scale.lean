import Mathlib.Tactic

namespace DAS.Scale


/-- Simultaneously lift a finite set of rational squares at its least possible scale. -/
def H1 : Prop :=
  ∀ S : Finset ℚ, (∀ z ∈ S, IsSquare z) →
    ∃ C : ℕ, 0 < C ∧
      (∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (C : ℚ)^2 * z) ∧
      ∀ D : ℕ, 0 < D → (∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (D : ℚ)^2 * z) → C ≤ D


theorem solve : H1 := by
  classical
  intro S hS
  let P (C : ℕ) (s : Finset ℚ) :=
    0 < C ∧ ∀ z ∈ s, ∃ m : ℕ, (m : ℚ)^2 = (C : ℚ)^2 * z
  have ex : ∃ C, P C S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by decide,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨C,hC,g⟩ := ih (fun z hz => hS z (Finset.mem_insert_of_mem hz))
      obtain ⟨q,hq⟩ := hS a (Finset.mem_insert_self _ _)
      have hd : 0 < q.den := q.den_pos
      have hx : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have hs : (q.num.natAbs : ℚ)^2 = (q.num : ℚ)^2 := by
        have hi : (q.num.natAbs : ℤ)^2 = q.num^2 := by
          rw [Int.natCast_natAbs, sq_abs]
        have castHi := congrArg (fun z : ℤ => (z : ℚ)) hi
        rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow] at castHi
        exact castHi
      refine ⟨C * q.den, Nat.mul_pos hC hd, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine ⟨C * q.num.natAbs, ?_⟩
        push_cast
        rw [mul_pow, hs, hx, hq]
        ring
      · obtain ⟨m,hm⟩ := g z hz
        refine ⟨m * q.den, ?_⟩
        push_cast
        rw [mul_pow,hm]
        ring
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun D hd hD => Nat.find_min' ex (show P D S from ⟨hd,hD⟩)⟩

#print axioms solve

end DAS.Scale
