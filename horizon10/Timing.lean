/- Timing of a deterministic read, and the latest-best reduction.
The concrete Latin graphs and generated Python remain external checks. -/
namespace Timing

variable {W S A B : Type}

theorem earlyCanWait (signal : W → S) (ok : W → A → B → Prop)
    (h : ∃ a : A, ∃ g : S → B, ∀ w, ok w a (g (signal w))) :
    ∃ f : S → A, ∃ g : S → B, ∀ w, ok w (f (signal w)) (g (signal w)) := by
  obtain ⟨a,g,p⟩ := h
  exact ⟨fun _ => a, g, p⟩

theorem delayedImpossible (signal : W → S) (ok : W → A → B → Prop)
    (apart : ∀ a : A, ∃ w : W, ∀ b : B, ¬ ok w a b) :
    ¬ ∃ a : A, ∃ g : S → B, ∀ w, ok w a (g (signal w)) := by
  intro h
  obtain ⟨a,g,p⟩ := h
  obtain ⟨w,hw⟩ := apart a
  exact hw _ (p w)

def pick (a b : A × Nat) := if a.2 ≤ b.2 then b else a

theorem latestBest (a b c : A × Nat) :
    pick (pick a b) c = pick a (pick b c) := by
  unfold pick
  by_cases h : a.2 ≤ b.2
  · rw [ite_eq_left h]
    by_cases k : b.2 ≤ c.2
    · rw [ite_eq_left k, ite_eq_left (Nat.le_trans h k)]
    · rw [ite_eq_right k, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases k : b.2 ≤ c.2
    · rw [ite_eq_left k]
    · have n : ¬ a.2 ≤ c.2 := fun q =>
        h (Nat.le_trans q (Nat.le_of_lt (Nat.lt_of_not_ge k)))
      rw [ite_eq_right k, ite_eq_right n, ite_eq_right h]

#print axioms earlyCanWait
#print axioms delayedImpossible
#print axioms latestBest
end Timing
