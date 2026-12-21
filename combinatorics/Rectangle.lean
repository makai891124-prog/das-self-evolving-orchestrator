/- Every probe on the pair of values can be transported separately.
   Specialize to the 0/1 indicator of any ordered symbol pair. -/
namespace Rectangle

variable {I X Y : Type}

def total (v : I → Nat) : List I → Nat
  | [] => 0
  | p :: ps => v p + total v ps

theorem regroup (w x y z : Nat) :
    w + x + (y + z) = w + y + (x + z) := by
  rw [Nat.add_assoc w x, ← Nat.add_assoc x, Nat.add_comm x y,
      Nat.add_assoc y, ← Nat.add_assoc w y]

theorem balance (cells : List I) (a c : I → X) (b d : I → Y)
    (f : X → Y → Nat) (locality : ∀ p, a p = c p ∨ b p = d p) :
    total (fun p => f (a p) (b p)) cells + total (fun p => f (c p) (d p)) cells =
    total (fun p => f (c p) (b p)) cells + total (fun p => f (a p) (d p)) cells := by
  induction cells with
  | nil => rfl
  | cons p ps ih =>
    simp only [total]
    rw [regroup, ih, regroup (f (c p) (b p))]
    cases locality p with
    | inl h => rw [h]
    | inr h => rw [h, Nat.add_comm (f (a p) (d p)) (f (c p) (d p))]

theorem close (cells : List I) (a c : I → X) (b d : I → Y)
    (f : X → Y → Nat) (locality : ∀ p, a p = c p ∨ b p = d p)
    (ab : total (fun p => f (a p) (b p)) cells = 1)
    (cb : total (fun p => f (c p) (b p)) cells = 1)
    (ad : total (fun p => f (a p) (d p)) cells = 1) :
    total (fun p => f (c p) (d p)) cells = 1 := by
  have h := balance cells a c b d f locality
  rw [ab, cb, ad] at h
  rw [Nat.add_comm 1] at h
  exact Nat.succ.inj h

#print axioms Rectangle.regroup
#print axioms Rectangle.balance
#print axioms Rectangle.close
end Rectangle
