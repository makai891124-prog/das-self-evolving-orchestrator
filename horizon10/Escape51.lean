namespace Escape51

-- A class of the third square contributes the number of different symbols
-- at the first endpoint plus that at the second endpoint.
private theorem balance (a b : Nat) : a + (b-a) = b + (a-b) := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
  | succ a ih =>
    cases b with
    | zero => rw [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
    | succ b =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.succ_add, Nat.succ_add, ih b]

def sum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => f a + sum f xs

def gain := sum (fun a => a-18)
def debt := sum (fun a => 18-a)

theorem ledger (xs : List Nat) :
    sum id xs + debt xs = 18 * xs.length + gain xs := by
  unfold debt gain
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum, sum, sum, List.length_cons, Nat.mul_succ, Nat.add_comm _ 18,
        Nat.add_add_add_comm, Nat.add_add_add_comm 18, ih]
    exact congrArg (fun z => z + (18 * xs.length + sum (fun v => v-18) xs))
      (balance a 18)

-- If the immediate reward is smaller by d, strict improvement is exactly
-- a reduction of the future deficit by more than d.
theorem sacrifice (old fresh : List Nat) (d : Nat) (len : old.length = fresh.length)
    (spent : gain old = gain fresh + d) :
    sum id old < sum id fresh ↔ debt fresh + d < debt old := by
  have h : sum id old + debt old = sum id fresh + (debt fresh + d) := by
    rw [ledger old, len, spent, ←Nat.add_assoc, ←ledger fresh, Nat.add_assoc]
  constructor
  · intro better
    apply Nat.lt_of_add_lt_add_left (n := sum id old)
    rw [h]
    exact Nat.add_lt_add_right better _
  · intro cheaper
    apply Nat.lt_of_add_lt_add_right (n := debt old)
    rw [h]
    exact Nat.add_lt_add_left cheaper _

-- A bound on future losses rules out every completion of the current pack.
theorem reject (xs : List Nat) (len : xs.length = 10) (need lower : Nat)
    (floor : lower ≤ debt xs) (prune : 180 + gain xs < need + lower) :
    sum id xs < need := by
  apply Nat.lt_of_add_lt_add_right (n := debt xs)
  rw [ledger, len]
  exact Nat.lt_of_lt_of_le prune (Nat.add_le_add (Nat.le_refl _) floor)

#print axioms balance
#print axioms ledger
#print axioms sacrifice
#print axioms reject

end Escape51
