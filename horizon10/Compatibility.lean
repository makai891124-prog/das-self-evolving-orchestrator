/- Compatibility is a joint constraint. No assumptions about the numeric search. -/
namespace Compatibility

variable {W A S : Type}

theorem commonImpliesPairs (hit : W → A → Prop)
    (h : ∃ a, ∀ w, hit w a) :
    ∀ u v, ∃ a, hit u a ∧ hit v a := by
  intro u v
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha u, ha v⟩

inductive Three where
  | p | q | r

open Three

theorem pairsDoNotSuffice :
    (∀ u v : Three, ∃ a : Three, u ≠ a ∧ v ≠ a) ∧
    ¬ (∃ a : Three, ∀ w : Three, w ≠ a) := by
  constructor
  · intro u v
    cases u <;> cases v
    · exact ⟨q, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨r, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨q, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨r, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨p, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨p, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨q, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨p, Three.noConfusion, Three.noConfusion⟩
    · exact ⟨p, Three.noConfusion, Three.noConfusion⟩
  · rintro ⟨a, universal⟩
    exact universal a rfl

theorem exactSignal (signal : W → S) (hit : W → A → Prop) (act : S → A) :
    (∀ w, hit w (act (signal w))) ↔
    ∀ s w, signal w = s → hit w (act s) := by
  constructor
  · intro h s w eq
    exact eq ▸ h w
  · intro h w
    exact h (signal w) w rfl

def travel (step : S → A → S) : S → List A → S
  | s, [] => s
  | s, a :: rest => travel step (step s a) rest

theorem closedContinuation (step : S → A → S) (observe : S → W)
    (rel : S → S → Prop)
    (now : ∀ x y, rel x y → observe x = observe y)
    (next : ∀ x y, rel x y → ∀ a, rel (step x a) (step y a))
    (path : List A) (x y : S) (h : rel x y) :
    observe (travel step x path) = observe (travel step y path) := by
  induction path generalizing x y with
  | nil => exact now x y h
  | cons a rest ih => exact ih _ _ (next x y h a)

#print axioms commonImpliesPairs
#print axioms pairsDoNotSuffice
#print axioms exactSignal
#print axioms closedContinuation
end Compatibility
