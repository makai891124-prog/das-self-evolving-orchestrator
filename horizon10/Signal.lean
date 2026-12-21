/- A finite coordinate witness, and why a clique forces an alphabet.
The concrete enumeration of graph edges is an external premise. -/
namespace Signal

theorem gap {ι : Type} (a b : ι → Nat) (xs : List ι) :
    (¬ ∀ i, i ∈ xs → b i ≤ a i) ↔ ∃ i, i ∈ xs ∧ a i < b i := by
  constructor
  · induction xs with
    | nil =>
      intro h
      exact False.elim (h (by intro i hi; cases hi))
    | cons x xs ih =>
      intro h
      cases Nat.lt_or_ge (a x) (b x) with
      | inl hl => exact ⟨x, .head _, hl⟩
      | inr hg =>
        have fail : ¬ ∀ i, i ∈ xs → b i ≤ a i := by
          intro hall
          apply h
          intro i hi
          cases hi with
          | head => exact hg
          | tail _ hp => exact hall i hp
        obtain ⟨i, hi, hl⟩ := ih fail
        exact ⟨i, .tail _ hi, hl⟩
  · intro e h
    obtain ⟨i, hi, hl⟩ := e
    exact (Nat.not_le_of_lt hl) (h i hi)

theorem discovery {ι α β : Type} (xs : List ι) (old : α → ι → Nat) (new : β → ι → Nat) :
    (∃ t : ι → Nat, (∃ b, ∀ i, i ∈ xs → t i ≤ new b i) ∧
      ¬ ∃ a, ∀ i, i ∈ xs → t i ≤ old a i) ↔
    ∃ b, ∀ a, ∃ i, i ∈ xs ∧ old a i < new b i := by
  constructor
  · intro h
    obtain ⟨t, ⟨b, hb⟩, hn⟩ := h
    refine ⟨b, ?_⟩
    intro a
    apply (gap (old a) (new b) xs).mp
    intro dominates
    exact hn ⟨a, fun i hi => Nat.le_trans (hb i hi) (dominates i hi)⟩
  · intro h
    obtain ⟨b, hb⟩ := h
    refine ⟨new b, ⟨b, fun i _ => Nat.le_refl _⟩, ?_⟩
    intro contrary
    obtain ⟨a, ha⟩ := contrary
    exact (gap (old a) (new b) xs).mpr (hb a) ha

def move (n v x : Nat) : Nat := if x = n then v else x

theorem capacity (k n : Nat) (f : Nat → Nat)
    (bounded : ∀ i, i < k → f i < n)
    (separate : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ n := by
  induction n generalizing k f with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact False.elim (Nat.not_lt_zero _ (bounded 0 (Nat.zero_lt_succ k)))
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk := Nat.lt_succ_self k
      have hn (i : Nat) (hi : i < k) : f i ≠ f k := by
        intro eq
        exact (Nat.ne_of_lt hi) (separate i k (Nat.lt_succ_of_lt hi) hk eq)
      apply Nat.succ_le_succ
      apply ih k (fun i => move n (f k) (f i))
      · intro i hi
        unfold move
        split
        · rename_i eq
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (bounded k hk))
            (fun h => hn i hi (eq.trans h.symm))
        · rename_i ne
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (bounded i (Nat.lt_succ_of_lt hi))) ne
      · intro i j hi hj h
        apply separate i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
        unfold move at h
        split at h <;> split at h
        · rename_i a b
          exact a.trans b.symm
        · exact False.elim (hn j hj h.symm)
        · exact False.elim (hn i hi h)
        · exact h

#print axioms Signal.gap
#print axioms Signal.discovery
#print axioms Signal.capacity
end Signal
