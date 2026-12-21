-- Local logical steps for the finite backup. No claims about enumeration or optimal scores.
namespace Shared
variable {T W : Type}

def succeeds (A : W → Prop) (ok : T → W → Prop) (t : T) : Prop :=
  ∀ w, A w → ok t w

theorem mono {A B : W → Prop} {ok : T → W → Prop} {t : T}
    (h : succeeds A ok t) (sub : ∀ w, B w → A w) : succeeds B ok t :=
  fun w hw => h w (sub w hw)

theorem unite {A B : W → Prop} {ok : T → W → Prop} {t : T} :
    succeeds (fun w => A w ∨ B w) ok t ↔ succeeds A ok t ∧ succeeds B ok t := by
  constructor
  · intro h
    exact ⟨mono h (fun _ hw => Or.inl hw), mono h (fun _ hw => Or.inr hw)⟩
  · intro h w hw
    exact hw.elim (h.1 w) (h.2 w)

theorem share {L R : T → Prop} :
    (∃ t, L t ∧ R t) → (∃ t, L t) ∧ (∃ t, R t) := by
  intro h
  obtain ⟨t, a, b⟩ := h
  exact ⟨⟨t,a⟩, ⟨t,b⟩⟩

theorem separate :
    ((∃ t : Bool, t = true) ∧ (∃ t : Bool, t = false)) ∧
    ¬ (∃ t : Bool, t = true ∧ t = false) := by
  refine ⟨⟨⟨true,rfl⟩,⟨false,rfl⟩⟩, ?_⟩
  intro h
  obtain ⟨_, a, b⟩ := h
  cases a.symm.trans b

theorem carry {old : Prop} {extra : T → Prop} (h : old) :
    ∀ t, old ∨ extra t := fun _ => Or.inl h

theorem mustUse {old : Prop} {extra : T → Prop} {t : T} (h : ¬ old)
    (k : old ∨ extra t) : extra t := k.elim (fun u => False.elim (h u)) id

#print axioms mono
#print axioms unite
#print axioms share
#print axioms separate
#print axioms carry
#print axioms mustUse
end Shared
