namespace Merge46

variable {α : Type}

-- A history must support any requested subset of insertions whenever possible.
def Can (P R : α → Prop) : Prop := ∃ x, P x ∧ R x

theorem all_requests (P Q : α → Prop) :
    (∀ R, Can P R ↔ Can Q R) ↔ ∀ x, P x ↔ Q x := by
  constructor
  · intro h x
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := (h (fun z => z = x)).mp ⟨x,hx,rfl⟩
      exact he ▸ hy
    · intro hx
      obtain ⟨y, hy, he⟩ := (h (fun z => z = x)).mpr ⟨x,hx,rfl⟩
      exact he ▸ hy
  · intro h R
    constructor
    · rintro ⟨x,hx,hr⟩
      exact ⟨x,(h x).mp hx,hr⟩
    · rintro ⟨x,hx,hr⟩
      exact ⟨x,(h x).mpr hx,hr⟩

-- With r fixed, witnesses x and y distinguish three possible insertion sets.
theorem no_binary_report (report : Bool → α → Prop) (a b d : Bool) (x y : α)
    (xa : report a x) (xb : ¬ report b x)
    (yd : report d y) (ya : ¬ report a y) (yb : ¬ report b y) : False := by
  have ab : a ≠ b := fun e => xb (e ▸ xa)
  have da : d ≠ a := fun e => ya (e ▸ yd)
  have db : d ≠ b := fun e => yb (e ▸ yd)
  cases a <;> cases b <;> cases d <;>
    first | exact ab rfl | exact da rfl | exact db rfl

-- One never-extendible insertion, one insertion needing a companion.
def Gap (z g : α) (partner S : α → Prop) : Prop :=
  S z ∨ (S g ∧ ∀ v, partner v → ¬ S v)

-- Four switches would always contain a subsequence gap-clear-gap-clear.
theorem no_return (z g : α) (partner A B C D : α → Prop)
    (ab : ∀ v, A v → B v) (bc : ∀ v, B v → C v)
    (cd : ∀ v, C v → D v) (firstGap : Gap z g partner A)
    (clear : ¬ Gap z g partner B) (laterGap : Gap z g partner C) :
    Gap z g partner D := by
  cases firstGap with
  | inl az => exact False.elim (clear (.inl (ab z az)))
  | inr ag =>
    cases laterGap with
    | inl cz => exact .inl (cd z cz)
    | inr cg =>
      exact False.elim (clear (.inr ⟨ab g ag.1,fun v hv bv => cg.2 v hv (bc v bv)⟩))

#print axioms all_requests
#print axioms no_binary_report
#print axioms no_return
end Merge46
