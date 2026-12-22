namespace Value49

-- Each reply leaves m different actions. Their success sets are disjoint
-- and have equal size within that reply. At most k can be tried.
def capacity (k : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => min k m + capacity k ms

def active (k : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => (if k < m then 1 else 0) + active k ms

private theorem min_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  cases Nat.lt_or_ge b a with
  | inl p => exact ite_eq_right (Nat.not_le_of_gt p)
  | inr p => exact Eq.trans (ite_eq_left p) (Nat.le_antisymm p h)

private theorem step (k m : Nat) :
    min (k+1) m = min k m + (if k < m then 1 else 0) := by
  cases Nat.lt_or_ge k m with
  | inl h => rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.le_of_lt h), ite_eq_left h]
  | inr h =>
    rw [min_right (Nat.le_succ_of_le h), min_right h,
        ite_eq_right (Nat.not_lt_of_le h), Nat.add_zero]

theorem growth (k : Nat) (ms : List Nat) :
    capacity (k+1) ms = capacity k ms + active k ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [capacity, capacity, active, step, ih]
    exact Nat.add_add_add_comm _ _ _ _

theorem diminishing (k : Nat) (ms : List Nat) :
    active (k+1) ms ≤ active k ms := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    rw [active, active]
    refine Nat.add_le_add ?_ ih
    cases Nat.lt_or_ge (k+1) m with
    | inl h =>
      have t : k < m := Nat.le_of_lt h
      rw [ite_eq_left h, ite_eq_left t]
      exact Nat.le_refl _
    | inr h =>
      rw [ite_eq_right (Nat.not_lt_of_le h)]
      exact Nat.zero_le _

-- Gross coverage with per-reply weight w. Subtracting a linear benchmark
-- per action preserves the same midpoint inequality until that benchmark caps.
theorem concave (k w : Nat) (ms : List Nat) :
    w * capacity (k+2) ms + w * capacity k ms ≤
      w * capacity (k+1) ms + w * capacity (k+1) ms := by
  have h := Nat.mul_le_mul_left w (diminishing k ms)
  rw [growth (k+1),Nat.mul_add,Nat.add_right_comm _ _ (w * capacity k ms),
      Nat.add_assoc]
  apply Nat.add_le_add (Nat.le_refl _)
  rw [growth k, Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) h

-- Exact counts from the C pivot at corner (0,5) for two query positions.
def q1 (k : Nat) := 10 * capacity k [5,9,5,9,5,4,6,4,5]
def q5 (k : Nat) := 8 * capacity k [8,4,8,4,8,9,7,9,8]

theorem flip : q5 7 < q1 7 ∧ q1 8 < q5 8 ∧ q1 9 = q5 9 ∧
    q1 13 = 40*13 ∧ q5 13 = 40*13 := by decide

-- Any symbol contributes at most 18 plus the positive excess over 18.
-- For a fixed orthogonal edge the last two projections add one such
-- contribution per symbol of the remaining square.
def total : List Nat → Nat
  | [] => 0
  | a :: xs => a + total xs

def extra : List Nat → Nat
  | [] => 0
  | a :: xs => (a-18) + extra xs

private theorem gap (a b : Nat) : a ≤ b + (a-b) := by
  induction b generalizing a with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.le_refl _
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      rw [Nat.succ_sub_succ, Nat.succ_add]
      exact Nat.succ_le_succ (ih a)

theorem quota (xs : List Nat) : total xs ≤ 18 * xs.length + extra xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have h := gap a 18
    rw [total, extra, List.length_cons, Nat.mul_succ, Nat.add_comm _ 18,
        Nat.add_add_add_comm]
    exact Nat.add_le_add h ih

theorem ceiling (xs : List Nat) (len : xs.length = 10) (cap : extra xs ≤ 10) :
    100 + total xs ≤ 290 := by
  have h := quota xs
  rw [len] at h
  exact Nat.add_le_add (Nat.le_refl 100)
    (Nat.le_trans h (Nat.add_le_add (Nat.le_refl (18*10)) cap))

theorem sharpen (xs : List Nat) (len : xs.length = 10) (cap : extra xs ≤ 7) :
    100 + total xs ≤ 287 := by
  have h := quota xs
  rw [len] at h
  exact Nat.add_le_add (Nat.le_refl 100)
    (Nat.le_trans h (Nat.add_le_add (Nat.le_refl (18*10)) cap))

#print axioms growth
#print axioms diminishing
#print axioms concave
#print axioms flip
#print axioms quota
#print axioms ceiling
#print axioms sharpen
end Value49
