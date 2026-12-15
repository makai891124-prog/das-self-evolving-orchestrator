/-!
# `ZeroAxiomRing.lean`: Standalone Zero-Import Multivariate `Int`/`Nat` Ring Normalizer (`[]`)

Self-contained constructive commutative ring & reflective multivariate polynomial normalizer
for `das-self-evolving-orchestrator` (`packages = []`, zero external dependencies,
`0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorry`, `0` `native_decide`).
-/

namespace DASZeroAxiom

def listGetD {α : Type u} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, i + 1, d => listGetD xs i d

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := by rw [nat_mul_assoc a b c]
      _ = a * (b * c + b) := (Nat.mul_add a (b * c) b).symm
      _ = a * (b * (c + 1)) := rfl

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => by change 0 * a + 0 = 0; rw [nat_zero_mul a]

theorem nat_one_mul : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_one_mul a)

theorem nat_mul_one : ∀ a : Nat, a * 1 = a
  | 0 => rfl
  | a + 1 => by rw [Nat.mul_comm (a + 1) 1, nat_one_mul]

theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by change (0 - n).pred = 0; rw [nat_zero_sub n]; rfl

theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => by change ((a + 1) - (b + 1)).pred = (a - b).pred; rw [nat_succ_sub_succ a b]

theorem nat_dichotomy_add : ∀ b a : Nat, (∃ t, a = b + t) ∨ (∃ t, b = a + (t + 1))
  | 0, a => Or.inl ⟨a, (Nat.zero_add a).symm⟩
  | b + 1, 0 => Or.inr ⟨b, (Nat.zero_add (b + 1)).symm⟩
  | b + 1, a + 1 =>
    match nat_dichotomy_add b a with
    | Or.inl ⟨t, ht⟩ => Or.inl ⟨t, by rw [ht, Nat.succ_add]⟩
    | Or.inr ⟨t, ht⟩ => Or.inr ⟨t, by rw [ht, Nat.succ_add]⟩

abbrev natEqBool : Nat → Nat → Bool := Nat.beq

theorem nat_eq_of_natEqBool : ∀ {a b : Nat}, natEqBool a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_natEqBool h)

def listNatEqBool : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match natEqBool a b with
    | true => listNatEqBool as bs
    | false => false

theorem listNat_eq_of_eqBool : ∀ {xs ys : List Nat}, listNatEqBool xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: as, b :: bs, h => by
    dsimp only [listNatEqBool] at h
    cases hab : natEqBool a b with
    | false => rw [hab] at h; exact Bool.noConfusion h
    | true =>
      rw [hab] at h
      rw [nat_eq_of_natEqBool hab, listNat_eq_of_eqBool h]

def intPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def intNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

private theorem subNatNat_zero_right (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  unfold Int.subNatNat; rw [nat_zero_sub n]; rfl

private theorem subNatNat_zero_left (n : Nat) : Int.subNatNat 0 (n + 1) = Int.negSucc n := rfl

private theorem int_eq_subNatNat : ∀ z : Int, z = Int.subNatNat (intPos z) (intNeg z)
  | .ofNat n => (subNatNat_zero_right n).symm
  | .negSucc _ => rfl

private theorem subNatNat_succ_succ (a b : Nat) :
    Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
  unfold Int.subNatNat; rw [nat_succ_sub_succ b a, nat_succ_sub_succ a b]

private theorem subNatNat_add_right : ∀ a b c : Nat,
    Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change Int.subNatNat ((a + c) + 1) ((b + c) + 1) = Int.subNatNat a b
    rw [subNatNat_succ_succ, subNatNat_add_right a b c]

private theorem subNatNat_add_left (c a b : Nat) :
    Int.subNatNat (c + a) (c + b) = Int.subNatNat a b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]; exact subNatNat_add_right a b c

private theorem subNatNat_pos (b u : Nat) : Int.subNatNat (b + u) b = Int.ofNat u := by
  have h := subNatNat_add_left b u 0
  rw [Nat.add_zero] at h
  rw [h, subNatNat_zero_right]

private theorem subNatNat_neg (a u : Nat) : Int.subNatNat a (a + (u + 1)) = Int.negSucc u := by
  have h := subNatNat_add_left a 0 (u + 1)
  rw [Nat.add_zero] at h
  rw [h, subNatNat_zero_left]

private theorem subNatNat_self (a : Nat) : Int.subNatNat a a = 0 := by
  have h := subNatNat_add_right 0 0 a
  rw [Nat.zero_add] at h
  exact h

private theorem subNatNat_eq_of_cross {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  calc Int.subNatNat a b
    _ = Int.subNatNat (a + d) (b + d) := (subNatNat_add_right a b d).symm
    _ = Int.subNatNat (c + b) (d + b) := by rw [h, Nat.add_comm b d]
    _ = Int.subNatNat c d := subNatNat_add_right c d b

private theorem int_negOfNat_eq_subNatNat : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n
  | 0 => rfl
  | _ + 1 => rfl

private theorem int_add_subNatNat (a b c d : Nat) :
    (Int.subNatNat a b) + (Int.subNatNat c d) = Int.subNatNat (a + c) (b + d) := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.ofNat (u + v) = Int.subNatNat ((b + u) + (d + v)) (b + d)
      rw [← subNatNat_zero_right (u + v)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero, Nat.add_assoc b u (d + v), ← Nat.add_assoc u d v,
          Nat.add_comm u d, Nat.add_assoc d u v, ← Nat.add_assoc b d (u + v),
          Nat.add_comm (b + d) (u + v)]
    · rw [subNatNat_neg c v]
      change Int.subNatNat u (v + 1) = Int.subNatNat ((b + u) + c) (b + (c + (v + 1)))
      apply subNatNat_eq_of_cross
      rw [← Nat.add_assoc b c (v + 1), Nat.add_comm u ((b + c) + (v + 1)),
          Nat.add_assoc (b + c) (v + 1) u, Nat.add_comm (v + 1) u,
          ← Nat.add_assoc (b + c) u (v + 1), Nat.add_assoc b c u,
          Nat.add_comm c u, ← Nat.add_assoc b u c]
  · rw [subNatNat_neg a u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.subNatNat v (u + 1) = Int.subNatNat (a + (d + v)) ((a + (u + 1)) + d)
      apply subNatNat_eq_of_cross
      rw [Nat.add_comm (a + (u + 1)) d, ← Nat.add_assoc d a (u + 1), Nat.add_comm d a,
          Nat.add_comm v ((a + d) + (u + 1)), Nat.add_assoc (a + d) (u + 1) v,
          Nat.add_comm (u + 1) v, ← Nat.add_assoc (a + d) v (u + 1), Nat.add_assoc a d v]
    · rw [subNatNat_neg c v]
      change Int.negSucc ((u + v) + 1) = Int.subNatNat (a + c) ((a + (u + 1)) + (c + (v + 1)))
      rw [← subNatNat_zero_left ((u + v) + 1)]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      calc (a + (u + 1)) + (c + (v + 1))
        _ = (a + c) + ((u + 1) + (v + 1)) := by
          rw [Nat.add_assoc a (u + 1), ← Nat.add_assoc (u + 1) c (v + 1),
              Nat.add_comm (u + 1) c, Nat.add_assoc c (u + 1) (v + 1), ← Nat.add_assoc a c]
        _ = (a + c) + (((u + v) + 1) + 1) := by
          have h1 : (u + 1) + (v + 1) = ((u + v) + 1) + 1 := by
            change ((u + 1) + v) + 1 = ((u + v) + 1) + 1
            rw [Nat.add_assoc u 1 v, Nat.add_comm 1 v, ← Nat.add_assoc u v 1]
          rw [h1]

private theorem int_neg_subNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    change Int.negOfNat u = Int.subNatNat b (b + u)
    rw [int_negOfNat_eq_subNatNat]
    have h := subNatNat_add_left b 0 u
    rw [Nat.add_zero] at h
    exact h.symm
  · rw [subNatNat_neg a u]
    change Int.ofNat (u + 1) = Int.subNatNat (a + (u + 1)) a
    rw [subNatNat_pos a (u + 1)]

private theorem int_mul_subNatNat (a b c d : Nat) :
    (Int.subNatNat a b) * (Int.subNatNat c d) = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rcases nat_dichotomy_add b a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [subNatNat_pos b u]
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.ofNat (u * v) = Int.subNatNat ((b + u) * (d + v) + b * d) ((b + u) * d + b * (d + v))
      rw [← subNatNat_zero_right (u * v)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_comm (u * v), Nat.add_assoc (b * d + u * d),
          Nat.add_comm (b * d) (b * v), Nat.add_assoc (b * v) (b * d) (u * v),
          Nat.add_comm (b * d) (u * v), ← Nat.add_assoc (b * v) (u * v) (b * d),
          ← Nat.add_assoc (b * d + u * d)]
    · rw [subNatNat_neg c v]
      let w := v + 1
      change Int.negOfNat (u * w) = Int.subNatNat ((b + u) * c + b * (c + w)) ((b + u) * (c + w) + b * c)
      rw [int_negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_assoc (b * c + u * c), Nat.add_assoc (b * w) (u * w) (b * c),
          Nat.add_comm (u * w) (b * c), ← Nat.add_assoc (b * w) (b * c) (u * w),
          Nat.add_comm (b * w) (b * c), ← Nat.add_assoc (b * c + u * c)]
  · rw [subNatNat_neg a u]
    let z := u + 1
    rcases nat_dichotomy_add d c with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [subNatNat_pos d v]
      change Int.negOfNat (z * v) = Int.subNatNat (a * (d + v) + (a + z) * d) (a * d + (a + z) * (d + v))
      rw [int_negOfNat_eq_subNatNat]
      apply subNatNat_eq_of_cross
      rw [Nat.zero_add]
      simp only [nat_add_mul, Nat.mul_add]
      rw [← Nat.add_assoc (a * d + z * d) (a * v) (z * v),
          ← Nat.add_assoc (a * d) ((a * d + z * d) + a * v) (z * v),
          Nat.add_comm (a * d + z * d) (a * v),
          ← Nat.add_assoc (a * d) (a * v) (a * d + z * d)]
    · rw [subNatNat_neg c v]
      let w := v + 1
      change Int.ofNat (z * w) = Int.subNatNat (a * c + (a + z) * (c + w)) (a * (c + w) + (a + z) * c)
      rw [← subNatNat_zero_right (z * w)]
      apply subNatNat_eq_of_cross
      rw [Nat.add_zero]
      simp only [nat_add_mul, Nat.mul_add]
      rw [Nat.add_comm (a * c + a * w) (a * c + z * c),
          ← Nat.add_assoc (a * c + z * c) (a * c) (a * w),
          Nat.add_comm (a * c + z * c) (a * c),
          Nat.add_assoc (a * c) (a * c + z * c) (a * w),
          Nat.add_comm (z * w),
          Nat.add_assoc (a * c) ((a * c + z * c) + a * w) (z * w),
          Nat.add_assoc (a * c + z * c) (a * w) (z * w)]

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat, int_add_subNatNat,
      Nat.add_comm (intPos x), Nat.add_comm (intNeg x)]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_add_subNatNat, int_add_subNatNat, int_add_subNatNat,
      Nat.add_assoc, Nat.add_assoc]

theorem int_zero_add (x : Int) : 0 + x = x := by
  change Int.subNatNat 0 0 + x = x
  rw [int_eq_subNatNat x, int_add_subNatNat, Nat.zero_add, Nat.zero_add, ← int_eq_subNatNat x]

theorem int_add_zero (x : Int) : x + 0 = x := by rw [int_add_comm, int_zero_add]

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_mul_subNatNat, int_mul_subNatNat,
      Nat.mul_comm (intPos x), Nat.mul_comm (intNeg x),
      Nat.mul_comm (intPos x), Nat.mul_comm (intNeg x),
      Nat.add_comm (intPos y * intNeg x)]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat]
  apply subNatNat_eq_of_cross
  simp only [nat_add_mul, Nat.mul_add, nat_mul_assoc]
  have h1 :
      ((intPos x * (intPos y * intPos z) + intNeg x * (intNeg y * intPos z)) +
       (intPos x * (intNeg y * intNeg z) + intNeg x * (intPos y * intNeg z))) =
      ((intPos x * (intPos y * intPos z) + intPos x * (intNeg y * intNeg z)) +
       (intNeg x * (intPos y * intNeg z) + intNeg x * (intNeg y * intPos z))) := by
    rw [Nat.add_assoc (intPos x * (intPos y * intPos z)),
        ← Nat.add_assoc (intNeg x * (intNeg y * intPos z)),
        Nat.add_comm (intNeg x * (intNeg y * intPos z)) (intPos x * (intNeg y * intNeg z)),
        Nat.add_assoc (intPos x * (intNeg y * intNeg z)),
        Nat.add_comm (intNeg x * (intNeg y * intPos z)),
        ← Nat.add_assoc (intPos x * (intPos y * intPos z))]
  have h2 :
      ((intPos x * (intPos y * intNeg z) + intNeg x * (intNeg y * intNeg z)) +
       (intPos x * (intNeg y * intPos z) + intNeg x * (intPos y * intPos z))) =
      ((intPos x * (intPos y * intNeg z) + intPos x * (intNeg y * intPos z)) +
       (intNeg x * (intPos y * intPos z) + intNeg x * (intNeg y * intNeg z))) := by
    rw [Nat.add_assoc (intPos x * (intPos y * intNeg z)),
        ← Nat.add_assoc (intNeg x * (intNeg y * intNeg z)),
        Nat.add_comm (intNeg x * (intNeg y * intNeg z)) (intPos x * (intNeg y * intPos z)),
        Nat.add_assoc (intPos x * (intNeg y * intPos z)),
        Nat.add_comm (intNeg x * (intNeg y * intNeg z)),
        ← Nat.add_assoc (intPos x * (intPos y * intNeg z))]
  rw [h1, h2]

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_add_subNatNat]
  apply subNatNat_eq_of_cross
  simp only [Nat.mul_add]
  have h1 :
      ((intPos x * intPos y + intPos x * intPos z) + (intNeg x * intNeg y + intNeg x * intNeg z)) =
      ((intPos x * intPos y + intNeg x * intNeg y) + (intPos x * intPos z + intNeg x * intNeg z)) := by
    rw [Nat.add_assoc (intPos x * intPos y), ← Nat.add_assoc (intPos x * intPos z),
        Nat.add_comm (intPos x * intPos z) (intNeg x * intNeg y),
        Nat.add_assoc (intNeg x * intNeg y), ← Nat.add_assoc (intPos x * intPos y)]
  have h2 :
      ((intPos x * intNeg y + intPos x * intNeg z) + (intNeg x * intPos y + intNeg x * intPos z)) =
      ((intPos x * intNeg y + intNeg x * intPos y) + (intPos x * intNeg z + intNeg x * intPos z)) := by
    rw [Nat.add_assoc (intPos x * intNeg y), ← Nat.add_assoc (intPos x * intNeg z),
        Nat.add_comm (intPos x * intNeg z) (intNeg x * intPos y),
        Nat.add_assoc (intNeg x * intPos y), ← Nat.add_assoc (intPos x * intNeg y)]
  rw [h1, h2]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm (x + y) z, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_one_mul (x : Int) : 1 * x = x := by
  change Int.subNatNat 1 0 * x = x
  rw [int_eq_subNatNat x, int_mul_subNatNat, nat_one_mul, nat_zero_mul, Nat.add_zero,
      nat_one_mul, nat_zero_mul, Nat.add_zero, ← int_eq_subNatNat x]

theorem int_mul_one (x : Int) : x * 1 = x := by rw [int_mul_comm, int_one_mul]

theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  change Int.subNatNat 0 0 * x = 0
  rw [int_eq_subNatNat x, int_mul_subNatNat, nat_zero_mul, nat_zero_mul]; rfl

theorem int_mul_zero (x : Int) : x * 0 = 0 := by rw [int_mul_comm, int_zero_mul]

theorem int_neg_eq_neg_one_mul (x : Int) : -x = (-1) * x := by
  change -x = Int.subNatNat 0 1 * x
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_mul_subNatNat,
      nat_zero_mul, nat_one_mul, Nat.zero_add, nat_zero_mul, nat_one_mul, Nat.zero_add]

def intPowZ (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPowZ x n * x

def isIntZero : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_ + 1) => false
  | .negSucc _ => false

theorem int_eq_of_isIntZero : ∀ {c : Int}, isIntZero c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

def trimExps : List Nat → List Nat
  | [] => []
  | e :: es =>
    match trimExps es with
    | [] => match e with | 0 => [] | _ + 1 => [e]
    | d :: ds => e :: d :: ds

def addExps : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addExps as bs

def isAllZeroExps : List Nat → Bool
  | [] => true
  | e :: es =>
    match e with
    | 0 => isAllZeroExps es
    | _ + 1 => false

def cmpExps : List Nat → List Nat → Ordering
  | [], bs =>
    match isAllZeroExps bs with
    | true => .eq
    | false => .lt
  | a :: as, [] =>
    match isAllZeroExps (a :: as) with
    | true => .eq
    | false => .gt
  | a :: as, b :: bs =>
    match Nat.ble a b with
    | false => .gt
    | true =>
      match Nat.ble b a with
      | true => cmpExps as bs
      | false => .lt

def evalMonom : List Int → List Nat → Int
  | _, [] => 1
  | [], e :: es => intPowZ 0 e * evalMonom [] es
  | v :: vs, e :: es => intPowZ v e * evalMonom vs es

private theorem evalMonom_nil_vars : ∀ es : List Nat,
    evalMonom [] (trimExps es) = evalMonom [] es
  | [] => rfl
  | e :: es => by
    dsimp only [trimExps]
    have ih := evalMonom_nil_vars es
    cases hte : trimExps es with
    | nil =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih
      cases e with
      | zero =>
        dsimp only [evalMonom, intPowZ]
        rw [int_one_mul, ← ih]
      | succ _ =>
        dsimp only [evalMonom]
        rw [← ih]
    | cons d ds =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih ⊢
      rw [ih]

theorem evalMonom_trimExps : ∀ (env : List Int) (es : List Nat),
    evalMonom env (trimExps es) = evalMonom env es
  | [], es => evalMonom_nil_vars es
  | _ :: _, [] => rfl
  | _ :: vs, e :: es => by
    dsimp only [trimExps]
    have ih := evalMonom_trimExps vs es
    cases hte : trimExps es with
    | nil =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih
      cases e with
      | zero =>
        dsimp only [evalMonom, intPowZ]
        rw [int_one_mul, ← ih]
      | succ _ =>
        dsimp only [evalMonom]
        rw [← ih]
    | cons d ds =>
      rw [hte] at ih
      dsimp only [evalMonom] at ih ⊢
      rw [ih]

private theorem intPowZ_add (x : Int) (a : Nat) : ∀ b : Nat, intPowZ x (a + b) = intPowZ x a * intPowZ x b
  | 0 => by rw [Nat.add_zero]; exact (int_mul_one _).symm
  | b + 1 => by
    change intPowZ x (a + b) * x = intPowZ x a * (intPowZ x b * x)
    rw [intPowZ_add x a b, int_mul_assoc]

theorem evalMonom_addExps : ∀ (env : List Int) (as bs : List Nat),
    evalMonom env (addExps as bs) = evalMonom env as * evalMonom env bs
  | _, [], _ => (int_one_mul _).symm
  | [], _ :: _, [] => (int_mul_one _).symm
  | _ :: _, _ :: _, [] => (int_mul_one _).symm
  | [], a :: as, b :: bs => by
    dsimp only [addExps, evalMonom]
    rw [intPowZ_add 0 a b, evalMonom_addExps [] as bs,
        int_mul_assoc (intPowZ 0 a), ← int_mul_assoc (intPowZ 0 b) (evalMonom [] as),
        int_mul_comm (intPowZ 0 b) (evalMonom [] as),
        int_mul_assoc (evalMonom [] as) (intPowZ 0 b), ← int_mul_assoc (intPowZ 0 a)]
  | v :: vs, a :: as, b :: bs => by
    dsimp only [addExps, evalMonom]
    rw [intPowZ_add v a b, evalMonom_addExps vs as bs,
        int_mul_assoc (intPowZ v a), ← int_mul_assoc (intPowZ v b) (evalMonom vs as),
        int_mul_comm (intPowZ v b) (evalMonom vs as),
        int_mul_assoc (evalMonom vs as) (intPowZ v b), ← int_mul_assoc (intPowZ v a)]

private theorem nat_eq_of_ble_both : ∀ {a b : Nat},
    Nat.ble a b = true → Nat.ble b a = true → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => Bool.noConfusion h
  | _ + 1, 0, h, _ => Bool.noConfusion h
  | _ + 1, _ + 1, h1, h2 => congrArg Nat.succ (nat_eq_of_ble_both h1 h2)

private theorem evalMonom_eq_one_of_allZero : ∀ (env : List Int) (es : List Nat),
    isAllZeroExps es = true → evalMonom env es = 1
  | _, [], _ => rfl
  | env, e :: es, h => by
    dsimp only [isAllZeroExps] at h
    cases e with
    | succ _ => exact Bool.noConfusion h
    | zero =>
      cases env with
      | nil =>
        dsimp only [evalMonom, intPowZ]
        rw [int_one_mul]
        exact evalMonom_eq_one_of_allZero [] es h
      | cons _ vs =>
        dsimp only [evalMonom, intPowZ]
        rw [int_one_mul]
        exact evalMonom_eq_one_of_allZero vs es h

theorem evalMonom_eq_of_cmp_eq : ∀ (env : List Int) (as bs : List Nat),
    cmpExps as bs = .eq → evalMonom env as = evalMonom env bs
  | env, [], bs, h => by
    dsimp only [cmpExps] at h
    cases hz : isAllZeroExps bs with
    | false => rw [hz] at h; exact Ordering.noConfusion h
    | true => exact (evalMonom_eq_one_of_allZero env bs hz).symm
  | env, a :: as, [], h => by
    dsimp only [cmpExps] at h
    cases hz : isAllZeroExps (a :: as) with
    | false => rw [hz] at h; exact Ordering.noConfusion h
    | true => exact evalMonom_eq_one_of_allZero env (a :: as) hz
  | env, a :: as, b :: bs, h => by
    dsimp only [cmpExps] at h
    cases h1 : Nat.ble a b with
    | false => rw [h1] at h; exact Ordering.noConfusion h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble b a with
      | false => rw [h2] at h; exact Ordering.noConfusion h
      | true =>
        rw [h2] at h
        have hab : a = b := nat_eq_of_ble_both h1 h2
        subst hab
        cases env with
        | nil =>
          dsimp only [evalMonom]
          rw [evalMonom_eq_of_cmp_eq [] as bs h]
        | cons _ vs =>
          dsimp only [evalMonom]
          rw [evalMonom_eq_of_cmp_eq vs as bs h]

abbrev MPolyZ := List (Int × List Nat)

def evalMPoly (env : List Int) : MPolyZ → Int
  | [] => 0
  | (c, es) :: rest => c * evalMonom env es + evalMPoly env rest

def mpolyInsert (c : Int) (es : List Nat) : MPolyZ → MPolyZ
  | [] =>
    match isIntZero c with
    | true => []
    | false => [(c, trimExps es)]
  | (d, fs) :: rest =>
    match cmpExps es fs with
    | .lt =>
      match isIntZero c with
      | true => (d, fs) :: rest
      | false => (c, trimExps es) :: (d, fs) :: rest
    | .eq =>
      match isIntZero (c + d) with
      | true => rest
      | false => (c + d, fs) :: rest
    | .gt => (d, fs) :: mpolyInsert c es rest

theorem eval_mpolyInsert (env : List Int) (c : Int) (es : List Nat) :
    ∀ p : MPolyZ, evalMPoly env (mpolyInsert c es p) = c * evalMonom env es + evalMPoly env p
  | [] => by
    dsimp only [mpolyInsert]
    cases hc : isIntZero c with
    | true =>
      dsimp only [evalMPoly]
      rw [int_eq_of_isIntZero hc, int_zero_mul, int_add_zero]
    | false =>
      dsimp only [evalMPoly]
      rw [evalMonom_trimExps]
  | (d, fs) :: rest => by
    dsimp only [mpolyInsert]
    cases hcmp : cmpExps es fs with
    | lt =>
      cases hc : isIntZero c with
      | true =>
        change evalMPoly env ((d, fs) :: rest) = c * evalMonom env es + evalMPoly env ((d, fs) :: rest)
        rw [int_eq_of_isIntZero hc, int_zero_mul, int_zero_add]
      | false =>
        dsimp only [evalMPoly]
        rw [evalMonom_trimExps]
    | eq =>
      have hm_eq : evalMonom env es = evalMonom env fs := evalMonom_eq_of_cmp_eq env es fs hcmp
      cases hs : isIntZero (c + d) with
      | true =>
        change evalMPoly env rest = c * evalMonom env es + (d * evalMonom env fs + evalMPoly env rest)
        rw [hm_eq, ← int_add_assoc, ← int_add_mul, int_eq_of_isIntZero hs, int_zero_mul, int_zero_add]
      | false =>
        change (c + d) * evalMonom env fs + evalMPoly env rest =
               c * evalMonom env es + (d * evalMonom env fs + evalMPoly env rest)
        rw [hm_eq, int_add_mul, int_add_assoc]
    | gt =>
      dsimp only [evalMPoly]
      rw [eval_mpolyInsert env c es rest, ← int_add_assoc,
          int_add_comm (d * evalMonom env fs), int_add_assoc]

def mpolyAdd : MPolyZ → MPolyZ → MPolyZ
  | [], q => q
  | (c, es) :: p, q => mpolyInsert c es (mpolyAdd p q)

theorem eval_mpolyAdd (env : List Int) :
    ∀ p q : MPolyZ, evalMPoly env (mpolyAdd p q) = evalMPoly env p + evalMPoly env q
  | [], _ => (int_zero_add _).symm
  | (c, es) :: p, q => by
    dsimp only [mpolyAdd, evalMPoly]
    rw [eval_mpolyInsert, eval_mpolyAdd env p q, int_add_assoc]

def mpolyScaleTerm (c : Int) (es : List Nat) : MPolyZ → MPolyZ
  | [] => []
  | (d, fs) :: rest => mpolyInsert (c * d) (addExps es fs) (mpolyScaleTerm c es rest)

theorem eval_mpolyScaleTerm (env : List Int) (c : Int) (es : List Nat) :
    ∀ q : MPolyZ, evalMPoly env (mpolyScaleTerm c es q) = (c * evalMonom env es) * evalMPoly env q
  | [] => (int_mul_zero _).symm
  | (d, fs) :: rest => by
    dsimp only [mpolyScaleTerm, evalMPoly]
    rw [eval_mpolyInsert, eval_mpolyScaleTerm env c es rest, evalMonom_addExps, int_mul_add]
    refine congrArg (· + (c * evalMonom env es) * evalMPoly env rest) ?_
    rw [int_mul_assoc c d, ← int_mul_assoc d (evalMonom env es),
        int_mul_comm d (evalMonom env es), int_mul_assoc (evalMonom env es) d, ← int_mul_assoc c]

def mpolyMul : MPolyZ → MPolyZ → MPolyZ
  | [], _ => []
  | (c, es) :: p, q => mpolyAdd (mpolyScaleTerm c es q) (mpolyMul p q)

theorem eval_mpolyMul (env : List Int) :
    ∀ p q : MPolyZ, evalMPoly env (mpolyMul p q) = evalMPoly env p * evalMPoly env q
  | [], _ => (int_zero_mul _).symm
  | (c, es) :: p, q => by
    dsimp only [mpolyMul, evalMPoly]
    rw [eval_mpolyAdd, eval_mpolyScaleTerm, eval_mpolyMul env p q, int_add_mul]

def mpolyNeg (p : MPolyZ) : MPolyZ := mpolyScaleTerm (-1) [] p

theorem eval_mpolyNeg (env : List Int) (p : MPolyZ) :
    evalMPoly env (mpolyNeg p) = -(evalMPoly env p) := by
  dsimp only [mpolyNeg]
  rw [eval_mpolyScaleTerm]
  dsimp only [evalMonom]
  rw [int_mul_one, ← int_neg_eq_neg_one_mul]

def mpolySub (p q : MPolyZ) : MPolyZ := mpolyAdd p (mpolyNeg q)

theorem eval_mpolySub (env : List Int) (p q : MPolyZ) :
    evalMPoly env (mpolySub p q) = evalMPoly env p - evalMPoly env q := by
  dsimp only [mpolySub]
  rw [eval_mpolyAdd, eval_mpolyNeg]; rfl

def varExps : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: varExps i

private theorem listGetD_nil {α : Type u} (d : α) : ∀ i : Nat, listGetD ([] : List α) i d = d
  | 0 => rfl
  | _ + 1 => rfl

private theorem evalMonom_varExps : ∀ (env : List Int) (i : Nat),
    evalMonom env (varExps i) = listGetD env i 0
  | [], 0 => by dsimp only [varExps, evalMonom, intPowZ, listGetD]; rw [int_one_mul, int_mul_one]
  | [], i + 1 => by dsimp only [varExps, evalMonom, intPowZ, listGetD]; rw [int_one_mul, evalMonom_varExps [] i, listGetD_nil]
  | _ :: _, 0 => by dsimp only [varExps, evalMonom, intPowZ, listGetD]; rw [int_one_mul, int_mul_one]
  | _ :: vs, i + 1 => by dsimp only [varExps, evalMonom, intPowZ, listGetD]; rw [int_one_mul, evalMonom_varExps vs i]

inductive MPolyExpr where
  | const : Int → MPolyExpr
  | var : Nat → MPolyExpr
  | neg : MPolyExpr → MPolyExpr
  | add : MPolyExpr → MPolyExpr → MPolyExpr
  | sub : MPolyExpr → MPolyExpr → MPolyExpr
  | mul : MPolyExpr → MPolyExpr → MPolyExpr

def MPolyExpr.denote (env : List Int) : MPolyExpr → Int
  | .const c => c
  | .var i => listGetD env i 0
  | .neg a => -(a.denote env)
  | .add a b => a.denote env + b.denote env
  | .sub a b => a.denote env - b.denote env
  | .mul a b => a.denote env * b.denote env

def MPolyExpr.norm : MPolyExpr → MPolyZ
  | .const c => mpolyInsert c [] []
  | .var i => mpolyInsert 1 (varExps i) []
  | .neg a => mpolyNeg a.norm
  | .add a b => mpolyAdd a.norm b.norm
  | .sub a b => mpolySub a.norm b.norm
  | .mul a b => mpolyMul a.norm b.norm

theorem MPolyExpr.eval_norm (env : List Int) :
    ∀ e : MPolyExpr, evalMPoly env e.norm = e.denote env
  | .const c => by
    dsimp only [norm, denote]
    rw [eval_mpolyInsert]
    dsimp only [evalMonom, evalMPoly]
    rw [int_mul_one, int_add_zero]
  | .var i => by
    dsimp only [norm, denote]
    rw [eval_mpolyInsert, evalMonom_varExps]
    dsimp only [evalMPoly]
    rw [int_one_mul, int_add_zero]
  | .neg a => by dsimp only [norm, denote]; rw [eval_mpolyNeg, eval_norm env a]
  | .add a b => by dsimp only [norm, denote]; rw [eval_mpolyAdd, eval_norm env a, eval_norm env b]
  | .sub a b => by dsimp only [norm, denote]; rw [eval_mpolySub, eval_norm env a, eval_norm env b]
  | .mul a b => by dsimp only [norm, denote]; rw [eval_mpolyMul, eval_norm env a, eval_norm env b]

def intEqBool (x y : Int) : Bool :=
  match x with
  | .ofNat a =>
    match y with
    | .ofNat b => natEqBool a b
    | .negSucc _ => false
  | .negSucc a =>
    match y with
    | .ofNat _ => false
    | .negSucc b => natEqBool a b

private theorem int_eq_of_intEqBool {x y : Int} (h : intEqBool x y = true) : x = y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (nat_eq_of_natEqBool h)
    | negSucc _ => exact Bool.noConfusion h
  | negSucc a =>
    cases y with
    | ofNat _ => exact Bool.noConfusion h
    | negSucc b => exact congrArg Int.negSucc (nat_eq_of_natEqBool h)

def mpolyEqBool : MPolyZ → MPolyZ → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (c1, e1) :: p1, (c2, e2) :: p2 =>
    match intEqBool c1 c2 with
    | false => false
    | true =>
      match listNatEqBool e1 e2 with
      | false => false
      | true => mpolyEqBool p1 p2

private theorem mpoly_eq_of_eqBool : ∀ {p1 p2 : MPolyZ}, mpolyEqBool p1 p2 = true → p1 = p2
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (c1, e1) :: p1, (c2, e2) :: p2, h => by
    dsimp only [mpolyEqBool] at h
    cases hc : intEqBool c1 c2 with
    | false => rw [hc] at h; exact Bool.noConfusion h
    | true =>
      rw [hc] at h
      cases he : listNatEqBool e1 e2 with
      | false => rw [he] at h; exact Bool.noConfusion h
      | true =>
        rw [he] at h
        rw [int_eq_of_intEqBool hc, listNat_eq_of_eqBool he, mpoly_eq_of_eqBool h]

theorem mpoly_eq (env : List Int) (e1 e2 : MPolyExpr)
    (h : mpolyEqBool e1.norm e2.norm = true) : e1.denote env = e2.denote env := by
  rw [← MPolyExpr.eval_norm env e1, ← MPolyExpr.eval_norm env e2, mpoly_eq_of_eqBool h]

inductive NatPolyExpr where
  | const : Nat → NatPolyExpr
  | var : Nat → NatPolyExpr
  | add : NatPolyExpr → NatPolyExpr → NatPolyExpr
  | mul : NatPolyExpr → NatPolyExpr → NatPolyExpr

def NatPolyExpr.denote (env : List Nat) : NatPolyExpr → Nat
  | .const c => c
  | .var i => listGetD env i 0
  | .add a b => a.denote env + b.denote env
  | .mul a b => a.denote env * b.denote env

def NatPolyExpr.toMPoly : NatPolyExpr → MPolyExpr
  | .const c => .const (c : Int)
  | .var i => .var i
  | .add a b => .add a.toMPoly b.toMPoly
  | .mul a b => .mul a.toMPoly b.toMPoly

private theorem listGetD_map_ofNat : ∀ (env : List Nat) (i : Nat),
    listGetD (env.map Int.ofNat) i 0 = Int.ofNat (listGetD env i 0)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetD_map_ofNat xs i

private theorem natPoly_cast_eq (env : List Nat) :
    ∀ e : NatPolyExpr, Int.ofNat (e.denote env) = e.toMPoly.denote (env.map Int.ofNat)
  | .const _ => rfl
  | .var i => (listGetD_map_ofNat env i).symm
  | .add a b => by
    dsimp only [NatPolyExpr.denote, NatPolyExpr.toMPoly, MPolyExpr.denote]
    rw [← natPoly_cast_eq env a, ← natPoly_cast_eq env b]; rfl
  | .mul a b => by
    dsimp only [NatPolyExpr.denote, NatPolyExpr.toMPoly, MPolyExpr.denote]
    rw [← natPoly_cast_eq env a, ← natPoly_cast_eq env b]; rfl

theorem nat_mpoly_eq (env : List Nat) (e1 e2 : NatPolyExpr)
    (h : mpolyEqBool e1.toMPoly.norm e2.toMPoly.norm = true) : e1.denote env = e2.denote env := by
  apply Int.ofNat.inj
  rw [natPoly_cast_eq env e1, natPoly_cast_eq env e2]
  exact mpoly_eq (env.map Int.ofNat) e1.toMPoly e2.toMPoly h

end DASZeroAxiom
