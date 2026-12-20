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

theorem tip43 {a : Type} (p : (a → Bool)) (xs : List (a)) : (cat (spanL p xs) (spanR p xs)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    repeat first | rw [cat] | rw [spanL] | rw [spanR]
    cases h : p x <;> first | rfl | exact ih | exact congrArg (List.cons _) ih
#print axioms tip43
end Evidence
