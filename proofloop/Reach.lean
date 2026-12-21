/- Label separation and equal accumulated observations.
   Only a finite suffix is summed. The transition abstraction is external. -/
namespace Reach

theorem indistinguishable (i j : Nat) :
    (∀ read : Nat → Nat, read i = read j) ↔ i = j :=
  ⟨fun h => h (fun x => x), fun eq read => congrArg read eq⟩

theorem singleton {p q : Nat → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x)
    (h : ∀ i j, p i → q j → ∀ read : Nat → Nat, read i = read j) :
    ∃ a, (∀ i, p i → i = a) ∧ (∀ j, q j → j = a) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  refine ⟨j, fun x hx => (indistinguishable x j).mp (h x j hx hj), ?_⟩
  intro y hy
  exact ((indistinguishable i y).mp (h i y hi hy)).symm.trans
    ((indistinguishable i j).mp (h i j hi hj))

def total (read : Nat → Nat → Nat) (act : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => total read act n + read n (act n)

theorem suffix (read : Nat → Nat → Nat) (left right : Nat → Nat)
    (h : ∀ t, left t = right t) (n : Nat) :
    total read left n = total read right n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih, h n]

theorem cancel {a b : Nat} : ∀ n : Nat, a + n ≤ b + n → a ≤ b
| 0, h => h
| n+1, h => cancel n (Nat.le_of_succ_le_succ h)

theorem preserve (a b n : Nat) (read : Nat → Nat → Nat) (left right : Nat → Nat)
    (h : ∀ t, left t = right t) :
    (a + total read left n ≤ b + total read right n) ↔ a ≤ b := by
  rw [suffix read left right h n]
  exact ⟨cancel _, fun v => Nat.add_le_add_right v _⟩

#print axioms indistinguishable
#print axioms singleton
#print axioms suffix
#print axioms cancel
#print axioms preserve
end Reach
