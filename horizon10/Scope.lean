/- These lemmas concern fixed observations and decisions, not the existence of MOLS. -/
namespace Scope

variable {World Sensor Reading Terminal : Type}

inductive Plan (Sensor Reading Terminal : Type) where
  | act (t : Terminal)
  | ask (sensor : Sensor) (cont : Reading → Plan Sensor Reading Terminal)

def run (read : Sensor → World → Reading) (w : World) :
    Plan Sensor Reading Terminal → Terminal
  | .act t => t
  | .ask p cont => run read w (cont (read p w))

theorem indistinguishable (read : Sensor → World → Reading)
    (a b : World) (same : ∀ p, read p a = read p b)
    (tree : Plan Sensor Reading Terminal) :
    run read a tree = run read b tree := by
  induction tree with
  | act t => rfl
  | ask p cont ih =>
    rw [run, run, same p]
    exact ih (read p b)

theorem noPlan (read : Sensor → World → Reading)
    (a b : World) (same : ∀ p, read p a = read p b)
    (ok : World → Terminal → Prop)
    (disjoint : ∀ t, ok a t → ¬ok b t)
    (tree : Plan Sensor Reading Terminal) :
    ¬ (∀ w, ok w (run read w tree)) := by
  intro good
  have h := good b
  rw [← indistinguishable read a b same tree] at h
  exact disjoint _ (good a) h

theorem enlargement (allows more : Terminal → Prop)
    (ok : World → Terminal → Prop)
    (incl : ∀ t, allows t → more t)
    (pick : World → Terminal)
    (safe : ∀ w, allows (pick w) ∧ ok w (pick w)) :
    ∀ w, more (pick w) ∧ ok w (pick w) :=
  fun w => ⟨incl _ (safe w).1, (safe w).2⟩

theorem commonTerminal (read : Sensor → World → Reading)
    (ok : World → Terminal → Prop)
    (t : Terminal) (h : ∀ w, ok w t) :
    ∀ w, ok w (run read w (.act t)) := h

theorem laterCounterexample (a b : Nat → Nat) (i : Nat) (h : a i ≠ b i) :
    ¬ (∀ j, a j = b j) := fun hall => h (hall i)

theorem mergeAfterSplit :
    ∃ a b : Nat → Nat, a 0 ≠ b 0 ∧ a 1 = b 1 ∧ a 2 ≠ b 2 ∧
      a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ b 0 ≤ b 1 ∧ b 1 ≤ b 2 := by
  exact ⟨(fun n => n), (fun _ => 1), by decide⟩

#print axioms indistinguishable
#print axioms noPlan
#print axioms enlargement
#print axioms commonTerminal
#print axioms laterCounterexample
#print axioms mergeAfterSplit
end Scope
