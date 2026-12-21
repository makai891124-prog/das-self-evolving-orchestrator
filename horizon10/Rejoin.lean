/- Zero imports. These are conditional structural results, not an enumeration proof. -/
namespace Rejoin

variable {Point Reward Query Answer : Type}

theorem recoverPoint (proposal : Point → Query) (undo : Query → Point)
    (inv : ∀ x, undo (proposal x) = x)
    (p q : Point) (h : proposal p = proposal q) : p = q := by
  have e := congrArg undo h
  rw [inv, inv] at e
  exact e

theorem exactContinuation (proposal : Point → Query) (undo : Query → Point)
    (inv : ∀ x, undo (proposal x) = x)
    (run : Point → Reward → Reward → Answer)
    (p q : Point) (old₁ old₂ best₁ best₂ : Reward)
    (hq : proposal p = proposal q) (hs : old₁ = old₂) (hb : best₁ = best₂) :
    run p old₁ best₁ = run q old₂ best₂ := by
  rw [recoverPoint proposal undo inv p q hq, hs, hb]

variable {W A : Type}

theorem missingHits (inGroup : W → Prop) (hit : W → A → Prop)
    (witness : ∀ a, ∃ w, inGroup w ∧ ¬ hit w a) :
    ¬ (∃ a, ∀ w, inGroup w → hit w a) := by
  rintro ⟨a, ok⟩
  obtain ⟨w, inside, blocked⟩ := witness a
  exact blocked (ok w inside)

theorem deleteOne (inGroup : W → Prop) (hit : W → A → Prop)
    (h : ∀ w, inGroup w → ∃ a, ∀ v, inGroup v → v ≠ w → hit v a)
    (smaller : W → Prop) (sub : ∀ v, smaller v → inGroup v)
    (miss : ∃ w, inGroup w ∧ ¬ smaller w) :
    ∃ a, ∀ v, smaller v → hit v a := by
  obtain ⟨w, inside, out⟩ := miss
  obtain ⟨a, ok⟩ := h w inside
  refine ⟨a, ?_⟩
  intro v hv
  exact ok v (sub v hv) (fun e => out (e ▸ hv))

inductive Four where
  | one | two | three | four

theorem orderFour :
    (∀ w : Four, ∃ a : Four, ∀ v : Four, v ≠ w → v ≠ a) ∧
    ¬ (∃ a : Four, ∀ v : Four, v ≠ a) := by
  constructor
  · exact fun w => ⟨w, fun _ h => h⟩
  · rintro ⟨a, h⟩
    exact h a rfl

#print axioms recoverPoint
#print axioms exactContinuation
#print axioms missingHits
#print axioms deleteOne
#print axioms orderFour
end Rejoin
