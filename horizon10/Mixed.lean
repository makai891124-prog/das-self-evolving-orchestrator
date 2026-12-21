-- The first untrusted reply may be fixed for free in a truthful simulation.
namespace Mixed
inductive Plan (W A : Type) where
  | endAt (x : A)
  | trusted (query : W → Bool) (child : Bool → Plan W A)
  | ordinary (query : W → Bool) (child : Bool → Plan W A)

variable {W A : Type}
open Plan

def play (w : W) : Plan W A → A
  | endAt x => x
  | trusted q next => play w (next (q w))
  | ordinary q next => play w (next (q w))

def safe (w : W) (ok : A → Prop) : Plan W A → Prop
  | endAt x => ok x
  | trusted q next => safe w ok (next (q w))
  | ordinary q next => safe w ok (next (q w)) ∧ ∀ b, ok (play w (next b))

def prune : Plan W A → Plan W A
  | endAt x => endAt x
  | trusted q next => trusted q (fun b => prune (next b))
  | ordinary _ next => next false

theorem prune_sound (w : W) (ok : A → Prop) (t : Plan W A)
    (h : safe w ok t) : ok (play w (prune t)) := by
  induction t with
  | endAt x => exact h
  | trusted q next ih => exact ih (q w) h
  | ordinary q next ih => exact h.2 false

inductive Depth : Plan W A → Nat → Prop where
  | leaf (x : A) (d : Nat) : Depth (endAt x) d
  | trusted {q : W → Bool} {c : Bool → Plan W A} {d : Nat}
      (children : ∀ b, Depth (c b) d) : Depth (Plan.trusted q c) (d+1)
  | ordinary {q : W → Bool} {c : Bool → Plan W A} {d : Nat}
      (children : ∀ b, Depth (c b) d) : Depth (Plan.ordinary q c) (d+1)

inductive Budget : Plan W A → Nat → Nat → Prop where
  | leaf (x : A) (d k : Nat) : Budget (endAt x) d k
  | trusted {q : W → Bool} {c : Bool → Plan W A} {d k : Nat}
      (children : ∀ b, Budget (c b) d k) : Budget (Plan.trusted q c) (d+1) (k+1)
  | ordinary {q : W → Bool} {c : Bool → Plan W A} {d k : Nat}
      (children : ∀ b, Budget (c b) d k) : Budget (Plan.ordinary q c) (d+1) k

theorem depth {t : Plan W A} {d k : Nat} (h : Budget t d k) : Depth t d := by
  induction h with
  | leaf x n _ => exact Depth.leaf x n
  | trusted _ ih => exact Depth.trusted ih
  | ordinary _ ih => exact Depth.ordinary ih

theorem prune_depth {t : Plan W A} {d k : Nat} (h : Budget t d k)
    (short : k < d) : Depth (prune t) (d-1) := by
  induction h with
  | leaf x n _ => exact Depth.leaf x (n-1)
  | @trusted q c n p kids ih =>
    have lt : p < n := Nat.lt_of_succ_lt_succ short
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero p lt)
    | succ m => exact Depth.trusted (fun b => ih b lt)
  | ordinary kids _ => exact depth (kids false)

#print axioms prune_sound
#print axioms depth
#print axioms prune_depth
end Mixed
