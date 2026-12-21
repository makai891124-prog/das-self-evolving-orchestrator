/- Proof obligations used by the independently derived checker. -/
namespace Invariant
variable {State : Type} (step : State → State → Prop) (emitsZero stable : State → Prop)

def safeFor (s : State) : Nat → Prop
  | 0 => True
  | n+1 => emitsZero s ∧ ∀ t, step s t → safeFor t n

theorem inductionCheck (guard : ∀ s, stable s → emitsZero s)
    (next : ∀ s t, stable s → step s t → stable t) :
    ∀ n s, stable s → safeFor step emitsZero s n := by
  intro n
  induction n with
  | zero => exact fun _ _ => True.intro
  | succ n ih =>
    intro s h
    exact And.intro (guard s h) (fun t u => ih t (next s t h u))

theorem prepend (s : State) (now : emitsZero s)
    (cont : ∀ t, step s t → stable t)
    (cert : ∀ n t, stable t → safeFor step emitsZero t n) (n : Nat) :
    safeFor step emitsZero s (n+1) :=
  And.intro now (fun t h => cert n t (cont t h))

theorem refute (s t : State) (allowed : step s t) (changed : ¬ emitsZero t) :
    ¬ safeFor step emitsZero s 2 := by
  intro h
  change emitsZero s ∧ ∀ z, step s z → safeFor step emitsZero z 1 at h
  have v := h.2 t allowed
  change emitsZero t ∧ _ at v
  exact changed v.1

#print axioms inductionCheck
#print axioms prepend
#print axioms refute
end Invariant
