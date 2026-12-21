-- Single-world membership, with at most one incorrect answer.
namespace Robust

def fresh (a answer : Bool) : Bool := a && answer
def spent (a b answer : Bool) : Bool := (b && answer) || (a && !answer)

theorem disjoint (a b s : Bool) (h : (a && b) = false) :
    (fresh a s && spent a b s) = false := by
  cases a <;> cases b <;> cases s <;> first | rfl | contradiction

theorem honest (a b : Bool) : fresh a true = a ∧ spent a b true = b := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem incorrect (a b : Bool) : fresh a false = false ∧ spent a b false = a := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem freshBoth (s : Bool) :
    (fresh true s || spent true false s) = true := by
  cases s <;> rfl

theorem secondError (a b : Bool) :
    spent (fresh a false) (spent a b false) false = false := by
  cases a <;> cases b <;> rfl

theorem constantLeaf {W T : Type} (a b : W → Prop) (ok : T → W → Prop) (t : T) :
    (∀ w, a w ∨ b w → ok t w) ↔ (∀ w, a w → ok t w) ∧ (∀ w, b w → ok t w) := by
  constructor
  · intro h
    exact ⟨fun w u => h w (Or.inl u), fun w u => h w (Or.inr u)⟩
  · intro h w hw
    exact hw.elim (h.1 w) (h.2 w)

#print axioms disjoint
#print axioms honest
#print axioms incorrect
#print axioms freshBoth
#print axioms secondError
#print axioms constantLeaf
end Robust
