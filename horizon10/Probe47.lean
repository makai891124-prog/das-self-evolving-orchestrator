namespace Probe47

variable {α : Type}

def Hit (K W : α → Prop) : Prop := ∃ x, K x ∧ W x

def Safe (K W : α → Prop) (x : α) : Prop := K x ∧ (Hit K W → W x)

-- A final unprobed slot is safe if all other legal slots were ruled out.
theorem last_slot (K W : α → Prop) (x : α) (kx : K x)
    (ruled : ∀ y, K y → W y → y = x) : Safe K W x := by
  refine ⟨kx,?_⟩
  rintro ⟨y,ky,wy⟩
  exact (ruled y ky wy) ▸ wy

-- If two different singleton requests remain possible, no one action is safe.
theorem probe_needed (K : α → Prop) (x y : α)
    (kx : K x) (ky : K y) (ne : x ≠ y) :
    ¬ ∃ z, Safe K (fun t => t = x) z ∧ Safe K (fun t => t = y) z := by
  rintro ⟨z,hx,hy⟩
  exact ne (Eq.trans (Eq.symm (hx.2 ⟨x,kx,rfl⟩)) (hy.2 ⟨y,ky,rfl⟩))

-- A complete request forces separation precisely when A hits and B misses.
theorem nested_request (A B W : α → Prop) (subset : ∀ z, B z → A z)
    (fallback : ∃ z, B z) (test : Hit A W ∨ ¬ Hit A W) :
    (∃ x, Safe A W x ∧ Safe B W x) ↔ (Hit A W → Hit B W) := by
  constructor
  · rintro ⟨x,ax,bx⟩ h
    exact ⟨x,bx.1,ax.2 h⟩
  · intro h
    cases test with
    | inl yes =>
      obtain ⟨x,bx,wx⟩ := h yes
      exact ⟨x,⟨subset x bx,fun _ => wx⟩,bx,fun _ => wx⟩
    | inr no =>
      obtain ⟨x,bx⟩ := fallback
      refine ⟨x,⟨subset x bx,fun y => False.elim (no y)⟩,bx,?_⟩
      rintro ⟨y,by',wy⟩
      exact False.elim (no ⟨y,subset y by',wy⟩)

private theorem distribute (x y k : Nat) : (x+y)*k = x*k+y*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,ih]
    exact Nat.add_add_add_comm _ _ _ _

private theorem associate (x y k : Nat) : x*y*k = x*(y*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add,ih]

private theorem expand (a b u v s t h p : Nat) :
    (a*u+b*s)*h+(a*v+b*t)*p = a*(u*h+v*p)+b*(s*h+t*p) := by
  rw [distribute,distribute,Nat.mul_add,Nat.mul_add,
      associate,associate,associate,associate]
  exact Nat.add_add_add_comm _ _ _ _

-- Two price certificates imply the same bound for every nonnegative mixture.
theorem between (a b u v s t h p g q : Nat)
    (l : u*h+v*p ≤ u*g+v*q) (r : s*h+t*p ≤ s*g+t*q) :
    (a*u+b*s)*h+(a*v+b*t)*p ≤ (a*u+b*s)*g+(a*v+b*t)*q := by
  rw [expand,expand]
  exact Nat.add_le_add (Nat.mul_le_mul_left a l) (Nat.mul_le_mul_left b r)

#print axioms last_slot
#print axioms probe_needed
#print axioms nested_request
#print axioms between
end Probe47
