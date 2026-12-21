/- Conditional claims only. The finite panels are checked separately by enumeration. -/
namespace Four

variable {World Action State Label Value : Type}

theorem oneBit (hit : World → Action → Prop)
    (proper : ∀ w, ∃ t, ∀ v, v ≠ w → hit v t)
    (bit : World → Bool) (a b : World) (ha : bit a = true) (hb : bit b = false) :
    ∃ x y, ∀ w, hit w (if bit w then y else x) := by
  obtain ⟨x, hx⟩ := proper a
  obtain ⟨y, hy⟩ := proper b
  refine ⟨x, y, fun w => ?_⟩
  cases e : bit w with
  | false =>
    exact hx w (fun h => by rw [h, ha] at e; cases e)
  | true =>
    exact hy w (fun h => by rw [h, hb] at e; cases e)

theorem cannotIgnore (hit : World → Action → Prop)
    (none : ∀ t, ∃ w, ¬hit w t)
    (observe : World → Label) (fixed : Label) (same : ∀ w, observe w = fixed)
    (plan : Label → Action) : ∃ w, ¬hit w (plan (observe w)) := by
  obtain ⟨w, h⟩ := none (plan fixed)
  exact ⟨w, by rw [same]; exact h⟩

theorem weightedFloor (g : Action → Nat) (bound : Nat)
    (lower : ∀ t, bound ≤ g t) (xs : List Action) :
    xs.length * bound ≤ (xs.map g).sum := by
  induction xs with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons a xs ih =>
    rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.add_comm (g a)]
    exact Nat.add_le_add ih (lower a)

def path (step : State → Label → State) (x : State) : List Label → State
  | [] => x
  | a :: rest => path step (step x a) rest

theorem allWords (R : State → State → Prop) (step : State → Label → State)
    (report : State → Value) (ok : ∀ x y, R x y → report x = report y)
    (closed : ∀ x y, R x y → ∀ a, R (step x a) (step y a))
    (xs : List Label) (x y : State) (h : R x y) :
    report (path step x xs) = report (path step y xs) := by
  induction xs generalizing x y with
  | nil => exact ok x y h
  | cons a xs ih => exact ih _ _ (closed x y h a)

theorem cacheSound (key : State → Label) (eval : Label → Value)
    (x y : State) (h : key x = key y) : eval (key x) = eval (key y) :=
  congrArg eval h

#print axioms oneBit
#print axioms cannotIgnore
#print axioms weightedFloor
#print axioms allWords
#print axioms cacheSound
end Four
