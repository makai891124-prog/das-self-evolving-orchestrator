-- Public backup choice after the last answer. The same outage is known at a leaf.
namespace Outage
variable {W A : Type}

def Fits (live : W → Prop) (ok : A → W → Prop) (x : A) :=
  ∀ w, live w → ok x w

theorem meet_iff (live : W → Prop) (ok : A → W → Prop) (x y : A) :
    (∀ w, live w → ok x w ∧ ok y w) ↔ Fits live ok x ∧ Fits live ok y := by
  constructor
  · exact fun h => ⟨fun w hw => (h w hw).1, fun w hw => (h w hw).2⟩
  · exact fun h w hw => ⟨h.1 w hw, h.2 w hw⟩

theorem two_cases (old x y : Prop) :
    ((old ∨ x) ∧ (old ∨ y)) ↔ (old ∨ (x ∧ y)) := by
  constructor
  · intro h
    cases h.1 with
    | inl a => exact Or.inl a
    | inr b =>
      cases h.2 with
      | inl a => exact Or.inl a
      | inr c => exact Or.inr ⟨b,c⟩
  · intro h
    cases h with
    | inl a => exact ⟨Or.inl a, Or.inl a⟩
    | inr bc => exact ⟨Or.inr bc.1, Or.inr bc.2⟩

theorem double_cover (P : A → Prop) [DecidableEq A] :
    ((∃ x, P x) ∧ (∀ lost : A, ∃ x, P x ∧ x ≠ lost)) ↔
      (∃ x y, P x ∧ P y ∧ x ≠ y) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.1
    obtain ⟨y, hy, hne⟩ := h.2 x
    exact ⟨y, x, hy, hx, hne⟩
  · intro h
    obtain ⟨x, y, hx, hy, ne⟩ := h
    refine ⟨⟨x,hx⟩,?_⟩
    intro lost
    by_cases hxl : x = lost
    · exact ⟨y, hy, fun hyl => ne (hxl.trans hyl.symm)⟩
    · exact ⟨x,hx,hxl⟩

#print axioms meet_iff
#print axioms two_cases
#print axioms double_cover
end Outage
