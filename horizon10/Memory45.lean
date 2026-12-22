-- After r = true, 10 must be separated from 00 and 11.
-- State 01 does not occur with r = true under one possible wrong bit.
namespace Memory45

def Apart (k : Bool → Bool → Bool) : Prop :=
  k true false ≠ k false false ∧ k true false ≠ k true true

def Code (target spare a b : Bool) : Bool :=
  if a then (if b then !target else target)
  else (if b then spare else !target)

private theorem opp {x y : Bool} (d : x ≠ y) : y = !x := by
  cases x <;> cases y
  · exact False.elim (d rfl)
  · rfl
  · rfl
  · exact False.elim (d rfl)

theorem four_codes (k : Bool → Bool → Bool) :
    Apart k ↔ ∃ c d, ∀ a b, k a b = Code c d a b := by
  constructor
  · intro h
    refine ⟨k true false,k false true,?_⟩
    intro a b
    cases a <;> cases b
    · exact opp h.1
    · rfl
    · rfl
    · exact opp h.2
  · rintro ⟨c,d,h⟩
    unfold Apart
    rw [h true false,h false false,h true true]
    cases c <;> exact ⟨fun t => Bool.noConfusion t,fun t => Bool.noConfusion t⟩

variable {A B : Type}

-- If two possible first messages must both use the unique admissible
-- first action, remembering the action cannot repair a code collision.
theorem same_action (admissible : A → Prop)
    (unique : ∀ x y, admissible x → admissible y → x = y)
    (act : Bool → A) (ok : ∀ a, admissible (act a))
    (k : Bool → Bool → Bool) (choose : A → Bool → B)
    (x : choose (act true) (k true false) ≠ choose (act false) (k false false))
    (y : choose (act true) (k true false) ≠ choose (act true) (k true true)) :
    Apart k := by
  have eq := unique _ _ (ok true) (ok false)
  constructor
  · intro h
    apply x
    rw [eq,h]
  · intro h
    apply y
    rw [h]

-- With a fourth action satisfying the strict two-read constraint,
-- even unrestricted later retrieval cannot complete a forbidden nested chain.
theorem late (three four five : A → Prop) (extend : A → A → Prop)
    (no_chain : ¬ ∃ x y z, three x ∧ four y ∧ five z ∧ extend x y ∧ extend y z)
    (x y : A) (hx : three x) (hy : four y) (hxy : extend x y)
    (finish : B → A) (r : B) (done : five (finish r)) :
    ¬ extend y (finish r) := by
  intro keep
  exact no_chain ⟨x,y,finish r,hx,hy,done,hxy,keep⟩

#print axioms four_codes
#print axioms same_action
#print axioms late
end Memory45
