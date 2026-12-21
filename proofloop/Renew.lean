/- Pure receipt properties. Interpreting a guard, the CPU model, and replay
   correctness are separate obligations. -/
namespace Renew

theorem conflict {S X : Type} (observe : S → X) (target : S → Bool)
    (a b : S) (same : observe a = observe b) (split : target a ≠ target b) :
    ¬ ∃ f : X → Bool, ∀ s, f (observe s) = target s := by
  intro h
  obtain ⟨f, h⟩ := h
  exact split (((h a).symm.trans (congrArg f same)).trans (h b))

theorem cached {S I : Type} (guard : I → S → Prop) (stable : S → Prop)
    (cert : ∀ i s, guard i s → stable s) (s : S)
    (hit : ∃ i, guard i s) : stable s := by
  obtain ⟨i, h⟩ := hit
  exact cert i s h

theorem weaken {S : Type} (small large valid : S → Prop)
    (sub : ∀ s, small s → large s) (checked : ∀ s, large s → valid s) :
    ∀ s, small s → valid s :=
  fun s h => checked s (sub s h)

theorem firstViolation (delta : Nat → Int) (t : Nat) (h : delta t ≠ 0) :
    ¬ ∀ i, delta i = 0 := fun all => h (all t)

-- Signed amounts via positive and negative components, without truncated subtraction.
abbrev Amount := Nat × Nat
def same (x y : Amount) := x.1 + y.2 = y.1 + x.2
def diff (x y : Amount) : Amount := (x.1 + y.2, x.2 + y.1)
def plus (x y : Amount) : Amount := (x.1 + y.1, x.2 + y.2)

theorem drift (old changed original replacement : Nat) :
    same (diff (replacement, changed) (original, old))
      (plus (old, changed) (replacement, original)) := by
  change replacement + old + (changed + original) =
    old + replacement + (changed + original)
  rw [Nat.add_comm replacement old]

theorem fixed (old changed original : Nat) :
    same (diff (original, changed) (original, old)) (old, changed) := by
  change original + old + changed = old + (changed + original)
  rw [Nat.add_comm original old, Nat.add_assoc, Nat.add_comm original changed]

#print axioms conflict
#print axioms cached
#print axioms weaken
#print axioms firstViolation
#print axioms drift
#print axioms fixed
end Renew
