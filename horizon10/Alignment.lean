/- Fixed actions under recodings and signal refinements. No finite search is assumed. -/
namespace Alignment
variable {W A S T : Type}

def Can (obs : W → S) (available : A → Prop) (hit : W → A → Prop) :=
  ∃ act : S → A, ∀ w, available (act (obs w)) ∧ hit w (act (obs w))

theorem refines (s : W → S) (t : W → T) (decode : T → S)
    (same : ∀ w, decode (t w) = s w) (available : A → Prop)
    (hit : W → A → Prop) (old : Can s available hit) :
    Can t available hit := by
  obtain ⟨act,h⟩ := old
  refine ⟨fun y => act (decode y), ?_⟩
  intro w
  change available (act (decode (t w))) ∧ hit w (act (decode (t w)))
  rw [same w]
  exact h w

theorem noSensorCanRescue (available : A → Prop) (hit : W → A → Prop)
    (w : W) (blocked : ∀ a, available a → ¬hit w a) (s : W → S) :
    ¬Can s available hit := by
  rintro ⟨act,h⟩
  exact blocked _ (h w).1 (h w).2

theorem strictRecoding (f : Nat → Nat)
    (ht : ∀ x y, x < y → f x < f y) (a b : Nat) :
    f a < f b ↔ a < b := by
  refine ⟨?_, ht a b⟩
  intro h
  cases Nat.lt_or_ge a b with
  | inl u => exact u
  | inr u =>
    cases Nat.eq_or_lt_of_le u with
    | inl e =>
      rw [e] at h
      exact False.elim (Nat.lt_irrefl _ h)
    | inr l => exact False.elim (Nat.lt_asymm h (ht _ _ l))

theorem unchangedAction (score : A → Nat) (a b : A) (eq : a = b) :
    ¬ score a < score b := by
  rw [eq]
  exact Nat.lt_irrefl _

#print axioms refines
#print axioms noSensorCanRescue
#print axioms strictRecoding
#print axioms unchangedAction
end Alignment
