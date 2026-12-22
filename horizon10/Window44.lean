-- General logical steps. Question counts and catalogue membership are
-- finite computational checks outside these lemmas.
namespace Window44

-- An audited discrepancy spends the sole error allowed by the model.
theorem spent (a b x y : Bool) (contract : a = x ∨ b = y) (first : a ≠ x) :
    b = y := by
  cases contract with
  | inl eq => exact False.elim (first eq)
  | inr eq => exact eq

variable {A : Type}

def Strict (three four five : A → Prop) (keep : A → A → Prop) :=
  ∃ t m e, three t ∧ four m ∧ five e ∧ keep t m ∧ keep m e

-- If the fourth menu is common to M and L, keeping all old items on
-- the M branch would yield a forbidden strictly optimal chain.
theorem must_change (three four five : A → Prop) (keep : A → A → Prop)
    (impossible : ¬ Strict three four five keep)
    (t middle late e : A)
    (ht : three t) (hm : four late) (he : five e)
    (same : middle = late) (first : keep t middle) :
    ¬ keep middle e := by
  intro last
  have h : four middle := same.symm ▸ hm
  exact impossible ⟨t,middle,e,ht,h,he,first,last⟩

-- To protect M, every observation class mixing M and L must be split.
-- If buying a verification is itself a function of visible history then
-- both trials in an indistinguishable pair incur the charge.
theorem pay_both {H : Type} (verify : H → Bool)
    (u v : H) (same : u = v) (m l : A)
    (no_split : verify u = false → m = l)
    (incompatible : m ≠ l) :
    verify u = true ∧ verify v = true := by
  have paid : verify u = true := by
    cases h : verify u with
    | true => rfl
    | false => exact False.elim (incompatible (no_split h))
  exact ⟨paid, same ▸ paid⟩

#print axioms spent
#print axioms must_change
#print axioms pay_both

end Window44
