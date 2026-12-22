-- A plan requires every leaf to have two backups.
-- Membership of a terminal in a leaf already includes reachability.
namespace Exchange

variable {A L P : Type}

def Pair (available : A → Prop) (fits : A → Prop) : Prop :=
  ∃ x y, available x ∧ available y ∧ fits x ∧ fits y ∧ x ≠ y

theorem weaken {S T : A → Prop} (sub : ∀ a, S a → T a)
    (R : A → Prop) (h : Pair R S) : Pair R T := by
  obtain ⟨x,y,hx,hy,fx,fy,ne⟩ := h
  exact ⟨x,y,hx,hy,sub x fx,sub y fy,ne⟩

theorem missing
    (R S : A → Prop) [DecidablePred R] (fits : A → Prop)
    (bad : ¬Pair R fits) (good : Pair S fits) :
    ∃ a, fits a ∧ S a ∧ ¬R a := by
  obtain ⟨x,y,sx,sy,fx,fy,ne⟩ := good
  by_cases hx : R x
  · exact ⟨y,fy,sy,fun hy => bad ⟨x,y,hx,hy,fx,fy,ne⟩⟩
  · exact ⟨x,fx,sx,hx⟩

theorem branch (R S : A → Prop) [DecidablePred R]
    (leaves : P → L → Prop) (fits : L → A → Prop) (pick : P → L)
    (deficit : ∀ p, leaves p (pick p) ∧ ¬Pair R (fits (pick p)))
    (success : ∃ p, ∀ l, leaves p l → Pair S (fits l)) :
    ∃ a, S a ∧ ¬R a ∧ ∃ p, fits (pick p) a := by
  obtain ⟨p,h⟩ := success
  obtain ⟨a,ha,hs,hr⟩ := missing R S _ (deficit p).2 (h (pick p) (deficit p).1)
  exact ⟨a,hs,hr,p,ha⟩

#print axioms weaken
#print axioms missing
#print axioms branch
end Exchange
