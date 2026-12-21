/- A fibre of a grid of order n+1 has n+1 slots. With n disjoint
   transversals one slot per fibre remains. An explicit option encoding
   keeps the proof independent of finite-set libraries. -/
namespace Missing
def Inj {A B : Type} (f : A → B) := ∀ x y, f x = f y → x = y
def Free {A B : Type} (f : A → B) (v : B) := ∀ x, f x ≠ v
def Gap (A : Type) := ∀ f : A → Option A, Inj f →
    ∃ v, Free f v ∧ ∀ w, Free f w → v = w

def flip {A : Type} [DecidableEq A] (a x : Option A) : Option A :=
  if x = a then none else if x = none then a else x

theorem invol {A : Type} [DecidableEq A] (a x : Option A) :
    flip a (flip a x) = x := by
  unfold flip
  by_cases hx : x = a
  · rw [ite_eq_left hx]
    by_cases ha : none = a
    · rw [ite_eq_left ha, ha, hx]
    · rw [ite_eq_right ha, ite_eq_left rfl, hx]
  · rw [ite_eq_right hx]
    by_cases hn : x = none
    · rw [ite_eq_left hn, ite_eq_left rfl, hn]
    · rw [ite_eq_right hn, ite_eq_right hx, ite_eq_right hn]

theorem raiseGap {A : Type} [DecidableEq A] (prev : Gap A) : Gap (Option A) := by
  intro f inj
  let a := f none
  let p := flip a
  have inv : ∀ x, p (p x) = x := invol a
  have pinj : Inj p := fun x y h => (inv x).symm.trans ((congrArg p h).trans (inv y))
  have fst : p (f none) = none := ite_eq_left rfl
  let g := fun i : A => (p (f (some i))).getD none
  have tail (i : A) : p (f (some i)) = some (g i) := by
    unfold g
    cases h : p (f (some i)) with
    | none => exact nomatch (inj _ _ (pinj _ _ (h.trans fst.symm)))
    | some v => rfl
  have gi : Inj g := by
    intro x y eq
    exact Option.some.inj (inj _ _ (pinj _ _ ((tail x).trans
      ((congrArg some eq).trans (tail y).symm))))
  obtain ⟨v,empty,only⟩ := prev g gi
  refine ⟨p (some v), ?_, ?_⟩
  · intro i h
    have z := (congrArg p h).trans (inv (some v))
    cases i with
    | none => exact nomatch (fst.symm.trans z)
    | some j => exact empty j (Option.some.inj ((tail j).symm.trans z))
  · intro w fw
    cases hw : p w with
    | none => exact False.elim (fw none (pinj _ _ (fst.trans hw.symm)))
    | some u =>
      have gap : Free g u := by
        intro j e
        exact fw (some j) (pinj _ _ ((tail j).trans ((congrArg some e).trans hw.symm)))
      exact pinj _ _ ((inv _).trans ((congrArg some (only u gap)).trans hw.symm))

def Slots : Nat → Type
  | 0 => Empty
  | n+1 => Option (Slots n)
instance dec (n : Nat) : DecidableEq (Slots n) := by
  induction n with
  | zero => exact (fun x => nomatch x)
  | succ n ih =>
    change DecidableEq (Option (Slots n))
    letI := ih
    exact inferInstance

theorem remaining (n : Nat) : Gap (Slots n) := by
  induction n with
  | zero =>
    intro f _
    refine ⟨none, (fun x => nomatch x), ?_⟩
    intro w _
    cases w with
    | none => rfl
    | some x => exact nomatch x
  | succ n ih => exact raiseGap ih

theorem tenth (used : Slots 9 → Slots 10) (distinct : Inj used) :
    ∃ gap, Free used gap ∧ ∀ w, Free used w → gap = w :=
  remaining 9 used distinct

-- Injection of the joint labels enforces one cell at most per intersection.
theorem cross {P S : Type} (a b : P → S) (joint : Inj (fun i => (a i,b i)))
    (i j : P) (ha : a i = a j) (hb : b i = b j) : i = j :=
  joint i j ((congrArg (fun z => (z, b i)) ha).trans (congrArg (Prod.mk (a j)) hb))
#print axioms invol
#print axioms raiseGap
#print axioms remaining
#print axioms tenth
#print axioms cross
end Missing
