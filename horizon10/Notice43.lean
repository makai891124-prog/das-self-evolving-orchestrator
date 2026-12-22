-- Distinct budgets for the same locked pair. All hypotheses are relative
-- to fixed menus and resource constraints. No numerical enumeration here.
namespace Notice43

variable {P M α : Type}

-- With one binary message, three pairwise disjoint path families cannot
-- all be served. The common decoder has no other schedule-dependent input.
theorem one_bit (E M L : P → Prop)
    (em : ∀ p, E p → M p → False)
    (el : ∀ p, E p → L p → False)
    (ml : ∀ p, M p → L p → False)
    (f : Bool → P) (a b c : Bool) :
    E (f a) → M (f b) → L (f c) → False := by
  intro x y z
  cases a <;> cases b <;> cases c
  · exact em _ x y
  · exact em _ x y
  · exact el _ x z
  · exact ml _ y z
  · exact ml _ y z
  · exact el _ x z
  · exact em _ x y
  · exact em _ x y

-- Delay is fatal if no early action could support both continuations.
theorem too_late (E M : P → Prop) (first : P → α)
    (apart : ∀ p q, E p → M q → first p ≠ first q)
    (p q : P) (same : first p = first q) (hp : E p) (hq : M q) : False :=
  apart p q hp hq same

-- Drop the inter-stage cancellation bound. Take strict third- and fourth-stage
-- menus from the late grant and the strict final menu from the early grant.
-- This gives a necessary pool-size test even for fully adaptive policies.
theorem common_pool (inside strict3 strict4 strict5 : M → Prop)
    (early late : Nat → M)
    (a : ∀ k, inside (early k)) (b : ∀ k, inside (late k))
    (s : strict3 (late 3)) (t : strict4 (late 4)) (u : strict5 (early 5)) :
    ∃ x y z, inside x ∧ inside y ∧ inside z ∧ strict3 x ∧ strict4 y ∧ strict5 z :=
  ⟨late 3, late 4, early 5, b 3, b 4, a 5, s, t, u⟩

#print axioms one_bit
#print axioms too_late
#print axioms common_pool

end Notice43
