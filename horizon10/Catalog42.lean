-- Scope: path consistency and the independent double-cover bound.
namespace Catalog42

variable {A B C D T Q : Type}

def Pre (r : A → B → Prop) (p : B → Prop) (x : A) : Prop :=
  ∃ y, r x y ∧ p y

-- A backward viability test preserves the same intermediate choices.
theorem retain (ab : A → B → Prop) (bc : B → C → Prop) (cd : C → D → Prop)
    (goal : D → Prop) (x : A) :
    Pre ab (Pre bc (Pre cd goal)) x ↔
      ∃ y z t, ab x y ∧ bc y z ∧ cd z t ∧ goal t := by
  constructor
  · rintro ⟨y,a,z,b,t,c,g⟩
    exact ⟨y,z,t,a,b,c,g⟩
  · rintro ⟨y,z,t,a,b,c,g⟩
    exact ⟨y,a,z,b,t,c,g⟩

-- Separate links need not share an intermediate node.
theorem incompatible :
    ((∃ b : Bool, b = true) ∧
     (∃ b c : Bool, b = c) ∧
     (∃ c : Bool, c = false)) ∧
    ¬ (∃ b c : Bool, b = true ∧ b = c ∧ c = false) := by
  refine ⟨⟨⟨true,rfl⟩, ⟨true,true,rfl⟩, ⟨false,rfl⟩⟩, ?_⟩
  rintro ⟨b,c,hb,h,hc⟩
  have htf : true = false := hb.symm.trans (h.trans hc)
  cases htf

def Pair (catalog allowed : T → Prop) : Prop :=
  ∃ u v, catalog u ∧ catalog v ∧ allowed u ∧ allowed v ∧ u ≠ v

-- At each question, a fixed adverse branch gives a necessary double cover.
-- Every successful strategy either stops at this leaf or asks one such question.
theorem cut (catalog stop : T → Prop) (response : Q → T → Prop)
    (h : Pair catalog stop ∨ ∃ q, Pair catalog (response q)) :
    Pair catalog (fun x => stop x ∨ ∃ q, response q x) := by
  cases h with
  | inl leaf =>
    obtain ⟨x,y,hx,hy,ax,ay,d⟩ := leaf
    exact ⟨x,y,hx,hy,Or.inl ax,Or.inl ay,d⟩
  | inr branch =>
    obtain ⟨q,x,y,hx,hy,ax,ay,d⟩ := branch
    exact ⟨x,y,hx,hy,Or.inr ⟨q,ax⟩,Or.inr ⟨q,ay⟩,d⟩

#print axioms retain
#print axioms incompatible
#print axioms cut

end Catalog42
