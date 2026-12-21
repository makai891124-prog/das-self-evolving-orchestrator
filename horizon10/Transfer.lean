/- Pure transfer principles. No numerical census enters these proofs. -/
namespace Exchange

theorem pairedChange (x y flip : Bool) :
    xor (xor x flip) (xor y flip) = xor x y := by
  cases x <;> cases y <;> cases flip <;> rfl

def mass {V : Type} (w : V → Nat) : List V → Nat
  | [] => 0
  | i :: xs => w i + mass w xs

theorem support {V : Type} (w : V → Nat) (xs : List V) :
    0 < mass w xs ↔ ∃ i, i ∈ xs ∧ 0 < w i := by
  induction xs with
  | nil =>
    constructor
    · intro h
      exact False.elim ((Nat.lt_irrefl 0) h)
    · intro h
      obtain ⟨i, hi, _⟩ := h
      cases hi
  | cons x xs ih =>
    constructor
    · intro h
      cases v : w x with
      | zero =>
        rw [mass, v, Nat.zero_add] at h
        obtain ⟨j, hj, p⟩ := ih.mp h
        exact ⟨j, .tail _ hj, p⟩
      | succ n => exact ⟨x, .head _, by rw [v]; exact Nat.zero_lt_succ _⟩
    · intro h
      obtain ⟨i, hi, p⟩ := h
      rw [mass]
      cases hi with
      | head => exact Nat.lt_of_lt_of_le p (Nat.le_add_right _ _)
      | tail _ hi =>
        exact Nat.lt_of_lt_of_le (ih.mpr ⟨i, hi, p⟩) (Nat.le_add_left _ _)

def propagate {V : Type} (N : V → List V) (seed : V → Nat) : Nat → V → Nat
  | 0 => seed
  | n+1 => fun i => mass (propagate N seed n) (N i)

theorem trapped {V : Type} (N : V → List V) (seed : V → Nat) (P : V → Prop)
    (root : ∀ i, 0 < seed i → P i)
    (closed : ∀ i j, j ∈ N i → P j → P i) (n : Nat) (i : V)
    (pos : 0 < propagate N seed n i) : P i := by
  induction n generalizing i with
  | zero => exact root i pos
  | succ n ih =>
    obtain ⟨j, hj, h⟩ := (support (propagate N seed n) (N i)).mp pos
    exact closed i j hj (ih j h)

#print axioms Exchange.pairedChange
#print axioms Exchange.support
#print axioms Exchange.trapped
end Exchange
