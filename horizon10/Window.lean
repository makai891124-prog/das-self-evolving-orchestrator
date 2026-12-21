/- Deterministic one-read policies. Moves include the identity wherever assumed. -/
namespace Window

variable {W P T S : Type}

def Can (first : P → Prop) (last : P → T → Prop)
    (obs : P → W → S) (good : W → T → Prop) : Prop :=
  ∃ p, first p ∧ ∃ f : S → T, ∀ w, last p (f (obs p w)) ∧ good w (f (obs p w))

theorem waitThenRead (first : P → Prop) (last : P → T → Prop)
    (obs : P → W → S) (good : W → T → Prop) (p : P) (canWait : first p)
    (target : T → Prop) (allReach : ∀ t, target t → last p t)
    (h : ∃ f : S → T, ∀ w, target (f (obs p w)) ∧ good w (f (obs p w))) :
    Can first last obs good := by
  obtain ⟨f,hf⟩ := h
  exact ⟨p,canWait,f,fun w => ⟨allReach _ (hf w).1, (hf w).2⟩⟩

theorem incompatible (first : P → Prop) (last : P → T → Prop)
    (obs : P → W → S) (good : W → T → Prop)
    (h : ∀ p, first p → ∃ u v, obs p u = obs p v ∧
        ∀ t, last p t → good u t → ¬ good v t) :
    ¬ Can first last obs good := by
  rintro ⟨p,hp,f,hf⟩
  obtain ⟨u,v,eq,bad⟩ := h p hp
  have hv := (hf v).2
  rw [← eq] at hv
  exact bad _ (hf u).1 (hf u).2 hv

theorem widenAfter (first : P → Prop) (a b : P → T → Prop)
    (obs : P → W → S) (good : W → T → Prop) (h : ∀ p t, a p t → b p t)
    (old : Can first a obs good) : Can first b obs good := by
  obtain ⟨p,hp,f,hf⟩ := old
  exact ⟨p,hp,f,fun w => ⟨h _ _ (hf w).1,(hf w).2⟩⟩

#print axioms waitThenRead
#print axioms incompatible
#print axioms widenAfter
end Window
