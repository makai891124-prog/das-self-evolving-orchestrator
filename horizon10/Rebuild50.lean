namespace Rebuild50

-- The i-th code stands for a distinct relative permutation. Codes with
-- identical support can cover different hidden permutations.
def support : Nat → List Nat
  | 0 => [2,3,4,5]
  | 1 => [2,3,4,5]
  | 2 => [1,2,3,6]
  | 3 => [2,3,4,6]
  | 4 => [1,3,5,7]
  | 5 => [1,4,7,8]
  | 6 => [2,4,7,8]
  | 7 => [1,5,7,8]
  | 8 => [1,2,4,9]
  | 9 => [2,4,6,9]
  | 10 => [2,4,6,9]
  | 11 => [2,5,7,9]
  | 12 => [4,7,8,9]
  | _ => []

def hit (reply i : Nat) := if (support i).contains reply then 1 else 0
def overlap (i : Nat) := if i == 7 then 1 else 0

def count (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => f i + count f xs

-- A certificate charging three requests to the slots of any fixed bank.
private theorem charge (i : Nat) :
    hit 5 i + hit 6 i + hit 8 i ≤ 1 + overlap i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => exact Nat.zero_le _

theorem capacity (xs : List Nat) :
    count (hit 5) xs + count (hit 6) xs + count (hit 8) xs ≤
      xs.length + count overlap xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [count, count, count, count, List.length_cons,
        Nat.add_add_add_comm (hit 5 i), Nat.add_add_add_comm
         (hit 5 i + hit 6 i), Nat.add_comm xs.length 1,
        Nat.add_add_add_comm 1]
    exact Nat.add_le_add (charge i) ih

theorem need_eleven (xs : List Nat) (once : count overlap xs ≤ 1)
    (r5 : 4 ≤ count (hit 5) xs) (r6 : 4 ≤ count (hit 6) xs)
    (r8 : 4 ≤ count (hit 8) xs) : 11 ≤ xs.length := by
  have h := Nat.le_trans (Nat.add_le_add (Nat.add_le_add r5 r6) r8) (capacity xs)
  exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.add_le_add (Nat.le_refl _) once))

def bank := [0,2,3,4,5,6,7,9,10,11,12]
def replies := [1,2,3,4,5,6,7,8,9]
theorem enough_eleven : bank.length = 11 ∧ count overlap bank = 1 ∧
    replies.map (fun r => min 4 (count (hit r) bank)) = [4,4,4,4,4,4,4,4,4] := by
  decide

-- A second query type offers at most eight states per action per reply.
theorem smaller_orbit : 9 * (8 * 4) < 9 * (10 * 4) := by decide

-- A symbol's score is at most 18 plus the packing weight assigned to it.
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

theorem quota (xs : List Nat) :
    count id xs ≤ 18 * xs.length + count (fun a => a-18) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [count, count, List.length_cons, Nat.mul_succ, Nat.add_comm _ 18,
        Nat.add_add_add_comm]
    exact Nat.add_le_add (gap a 18) ih

theorem bound (xs : List Nat) (len : xs.length = 10)
    (cap : count (fun a => a-18) xs ≤ 8) : 100 + count id xs ≤ 288 := by
  have h := quota xs
  rw [len] at h
  exact Nat.add_le_add (Nat.le_refl 100)
    (Nat.le_trans h (Nat.add_le_add (Nat.le_refl (18*10)) cap))

#print axioms charge
#print axioms capacity
#print axioms need_eleven
#print axioms enough_eleven
#print axioms smaller_orbit
#print axioms quota
#print axioms bound
end Rebuild50
