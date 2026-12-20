import Init
namespace Evidence

-- Independent definitions. Proof search does not import List theorems.
def cat {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: cat xs ys

def grab {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: grab n xs

def omitN {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => omitN n xs

def each {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: each f xs

def pairUp {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => (x,y) :: pairUp xs ys

def keep {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: keep p xs else keep p xs

def spanL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: spanL p xs else []

def spanR {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then spanR p xs else x :: xs

theorem tip93 {a : Type} (x : Nat) (y : Nat) (z : List (a)) (w : Nat) : (omitN w (omitN x (omitN y z))) = (omitN y (omitN x (omitN w z))) := by
  have merge (i j : Nat) (v : List a) : omitN i (omitN j v) = omitN (i + j) v := by
    induction j generalizing v with
    | zero => rw [Nat.add_zero]; rfl
    | succ j ih =>
      rw [Nat.add_succ]
      cases v with
      | nil => cases i <;> rfl
      | cons x xs => exact ih xs
  have swap (i j : Nat) (v : List a) : omitN i (omitN j v) = omitN j (omitN i v) := by
    rw [merge, merge, Nat.add_comm]
  rw [swap w x, swap w y, swap x y]
#print axioms tip93
end Evidence
