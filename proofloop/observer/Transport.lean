/- Discrete signed rotations. Each coordinate is a formal difference p - n.
   These are equalities of encodings, not quotient or smooth manifold results. -/
namespace Transport
structure D where
  p : Nat
  n : Nat
def neg (x : D) : D := ⟨x.n,x.p⟩
structure Q where
  a : D
  b : D
  c : D
  d : D
def i (x : Q) : Q := ⟨neg x.b, x.a, neg x.d, x.c⟩
def j (x : Q) : Q := ⟨neg x.c, x.d, x.a, neg x.b⟩
def opposite (x : Q) : Q := ⟨neg x.a, neg x.b, neg x.c, neg x.d⟩

theorem inverse (x : Q) : i (i (i (i x))) = x := rfl
theorem order (x : Q) : i (j x) = opposite (j (i x)) := rfl
def e : Q := ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
theorem witness : i (j e) ≠ j (i e) := by
  intro h
  exact Nat.noConfusion (congrArg (fun q => q.d.p) h : 1 = 0)

-- A lossless two-scale lifting step with any integer-valued predictor.
def pack (f : Nat → Nat) (z : Nat × Nat) := (z.1, z.2 + f z.1)
def unpack (f : Nat → Nat) (z : Nat × Nat) := (z.1, z.2 - f z.1)
private theorem cancel (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b+1 => Eq.trans (Nat.succ_sub_succ (a+b) b) (cancel a b)
theorem lossless (f : Nat → Nat) (z : Nat × Nat) : unpack f (pack f z) = z :=
  congrArg (fun y => (z.1,y)) (cancel z.2 (f z.1))

-- A projection alone loses the residual.
theorem coarse : ¬ (∀ a b : Nat × Nat, a.1 = b.1 → a = b) := by
  intro h
  exact Nat.noConfusion (congrArg Prod.snd (h (0,0) (0,1) rfl) : 0 = 1)

#print axioms inverse
#print axioms order
#print axioms witness
#print axioms lossless
#print axioms coarse
end Transport
