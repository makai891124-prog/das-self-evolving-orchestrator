import OMAReductions.R_mo_375295_R1
import Mathlib.Tactic

-- Reduction mo-375295.R1.H2.R1 of step mo-375295.R1.H2
-- Credit: @makai891124-prog
-- Source: https://mathoverflow.net/questions/375295
-- Uses the reconstruction and modular sieve in the merged reduction mo-375295.R1.

/-!
Divide the eight off-centre squares by the centre square. Two positive rational
roots now determine the whole grid. The strict upper bound keeps the smallest
square away from zero. The other six tests use rational squares only.
The simultaneous denominator lemma is independent of the grid size.
-/

namespace OMA.R_mo_375295_R1_H2_R1

/-- Simultaneously lift a finite set of rational squares at its least possible scale. -/
def H1 : Prop :=
  ∀ S : Finset ℚ, (∀ z ∈ S, IsSquare z) →
    ∃ C : ℕ, 0 < C ∧
      (∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (C : ℚ)^2 * z) ∧
      ∀ D : ℕ, 0 < D → (∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (D : ℚ)^2 * z) → C ≤ D

/-- Search on the open region above the unit level, with just six further square tests. -/
def H2 : Prop :=
  ∃ a b : ℚ, 1 < a^2 ∧ a^2 < b^2 ∧ a^2 + 2*b^2 < 4 ∧
    IsSquare (2-a^2) ∧ IsSquare (2-b^2) ∧
    IsSquare (a^2+b^2-1) ∧ IsSquare (3-a^2-b^2) ∧
    IsSquare (a^2+2*b^2-2) ∧ IsSquare (4-a^2-2*b^2)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_375295_R1.H2 := by
  rintro liftAll ⟨a,b,ha,hb,room,sa,sb,sp,sm,sq,sr⟩
  let s := a^2 - 1
  let t := b^2 - 1
  have hs : 0 < s := by unfold s; linarith
  have ht : s < t := by unfold s t; linarith
  have hroom : s + 2*t < 1 := by unfold s t; linarith
  let F : Finset ℚ := {s,t,s+t,s+2*t}
  have signs : ∀ z ∈ F, IsSquare (1+z) ∧ IsSquare (1-z) := by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · unfold s
      rw [show 1+(a^2-1) = a*a by ring, show 1-(a^2-1) = 2-a^2 by ring]
      exact ⟨⟨a,rfl⟩,sa⟩
    · unfold t
      rw [show 1+(b^2-1) = b*b by ring, show 1-(b^2-1) = 2-b^2 by ring]
      exact ⟨⟨b,rfl⟩,sb⟩
    · rw [show 1+(s+t) = a^2+b^2-1 by unfold s t; ring,
          show 1-(s+t) = 3-a^2-b^2 by unfold s t; ring]
      exact ⟨sp,sm⟩
    · rw [show 1+(s+2*t) = a^2+2*b^2-2 by unfold s t; ring,
          show 1-(s+2*t) = 4-a^2-2*b^2 by unfold s t; ring]
      exact ⟨sq,sr⟩
  let S := (F.image (fun z => 1+z)) ∪ (F.image (fun z => 1-z))
  have sqS : ∀ z ∈ S, IsSquare z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      exact (signs w hw).1
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      exact (signs w hw).2
  obtain ⟨c,hc,scale,_⟩ := liftAll S sqS
  have pos : 0 < (c : ℚ)^2 := by positivity
  have pair (z : ℚ) (hz : z ∈ F) (hpos : 0 < z) (hlt : z < 1) :
      ∃ d : ℕ, (d : ℚ) = (c : ℚ)^2*z ∧
        ∃ u v : ℕ, 0 < v ∧ u^2 = c^2+d ∧ v^2+d = c^2 := by
    obtain ⟨u,hu⟩ := scale (1+z) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    obtain ⟨v,hv⟩ := scale (1-z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
    have h : (c : ℚ)^2 ≤ (u : ℚ)^2 := by nlinarith [mul_pos pos hpos]
    have h' : c^2 ≤ u^2 := by exact_mod_cast h
    have hv' : 0 < v := Nat.pos_of_ne_zero (by
      intro he
      have := mul_pos pos (sub_pos.mpr hlt)
      rw [← hv] at this
      simp [he] at this)
    have cast : ((u^2-c^2 : ℕ) : ℚ) = (c : ℚ)^2*z := by
      rw [Nat.cast_sub h']
      push_cast
      linarith
    refine ⟨_,cast,u,v,hv',by omega,?_⟩
    have : (v : ℚ)^2 + ((u^2-c^2 : ℕ) : ℚ) = (c : ℚ)^2 := by linarith
    exact_mod_cast this
  obtain ⟨x,hx,px⟩ := pair s (by simp [F]) hs (by linarith)
  obtain ⟨y,hy,py⟩ := pair t (by simp [F]) (by linarith) (by linarith)
  obtain ⟨z,hz,pz⟩ := pair (s+t) (by simp [F]) (by linarith) (by linarith)
  obtain ⟨w,hw,pw⟩ := pair (s+2*t) (by simp [F]) (by linarith) hroom
  have xp : 0 < x := by
    have : 0 < (x : ℚ) := hx.symm ▸ mul_pos pos hs
    exact_mod_cast this
  have xy : x < y := by
    have : (x : ℚ) < y := by rw [hx,hy]; exact mul_lt_mul_of_pos_left ht pos
    exact_mod_cast this
  have ze : z = x+y := by
    have : (z : ℚ) = x+(y : ℚ) := by rw [hx,hy,hz]; ring
    exact_mod_cast this
  have we : w = x+2*y := by
    have : (w : ℚ) = x+2*(y : ℚ) := by rw [hx,hy,hw]; ring
    exact_mod_cast this
  subst z
  subst w
  obtain ⟨l,m,pl,el⟩ := OMA.R_mo_375295_R1.reconstruct_same xp px
  obtain ⟨j,k,pj,ej⟩ := OMA.R_mo_375295_R1.reconstruct_same (by omega : 0 < y) py
  obtain ⟨u,v,pu,eu⟩ := OMA.R_mo_375295_R1.reconstruct_same (by omega : 0 < x+y) pz
  obtain ⟨r,q,pr,er⟩ := OMA.R_mo_375295_R1.reconstruct_same (by omega : 0 < x+2*y) pw
  apply OMA.R_mo_375295_R1.necessary
  refine ⟨c,l,m,j,k,u,v,r,q,hc,pl,pj,pu,pr,?_,by omega,by omega,by omega,by omega,by omega⟩
  have diff {i j k l : ℕ} (h : i*j < k*l) : (i,j) ≠ (k,l) := by
    rintro ⟨⟩
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_self, and_true, not_or]
  exact ⟨⟨diff (by omega),diff (by omega),diff (by omega)⟩,
    ⟨diff (by omega),diff (by omega)⟩,diff (by omega)⟩

end OMA.R_mo_375295_R1_H2_R1
