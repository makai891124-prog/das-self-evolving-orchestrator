/-
Copyright (c) 2026 Phase 9 Theoretical Physics Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xinghan Formalization Architect
-/
module

public import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PoissonBracketJacobi
public import PhyslibAlpha.ClassicalMechanics.MomentMap.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# Canonical symplectic transformations and Liouville's theorem

Symplectic geometry of phase space, canonical invariance of the Poisson bracket and Hamilton's
equations, Liouville's theorem, and the identification `Sp(2, R) ≃* SL(2, R)`.

## i. Overview

On the phase space `X × X` over an arbitrary real Hilbert space `X` (following the momentum-first
convention `(p, q)` of `Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket`), the
canonical symplectic 2-form is `ω((p₁, q₁), (p₂, q₂)) = ⟪p₁, q₂⟫ - ⟪q₁, p₂⟫`. We prove that `ω`
is an alternating non-degenerate bilinear form (`IsSymplecticForm`) and that the Hamiltonian
vector field `X_H(p, q) = (-∇_q H, ∇_p H)` is its symplectic gradient (`IsSymplecticGradient`),
bridging the coordinate Poisson bracket API with `PhyslibAlpha.ClassicalMechanics.MomentMap.Basic`.

Using the non-degeneracy of `ω`, we prove coordinate-freely on any real Hilbert space `X` that
every differentiable symplectomorphism `Φ : X × X → X × X` (linear or nonlinear, whose Fréchet
derivative `DΦ(p, q)` is a symplectic continuous linear equivalence) preserves the Poisson bracket:
`{f ∘ Φ, g ∘ Φ}(p, q) = {f, g}(Φ(p, q))`. Along any Hamiltonian flow, we deduce instantaneous
conservation of the Hamiltonian (`∂ₜ H = 0`), Noether-Poisson conservation
(`{F, H} = 0 → ∂ₜ F = 0`), and exact canonical covariance of Hamilton's equations `hamiltonEqOp`
under every linear symplectomorphism.

Specializing to finite-dimensional Euclidean phase space `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`,
we establish an exact equivalence between membership in Mathlib's `Matrix.symplecticGroup ι ℝ`
(`Sp(2n, ℝ)`) and preservation of `canonicalSympForm`. Every `S ∈ Sp(2n, ℝ)` induces a continuous
linear symplectomorphism `symplecticPhaseCLE S` which preserves Poisson brackets, canonical
coordinate brackets `{Qᵢ, Pⱼ} = δᵢⱼ`, and Hamilton's equations, satisfies `det S = 1` and
`|det S| = 1`, and preserves every additive Haar measure (including Lebesgue phase-space volume,
yielding Liouville's theorem `MeasurePreserving (symplecticPhaseCLE S) volume volume`). Finally, we
prove the multiplicative group isomorphism `Sp(2, R) ≃* SL(2, R)` over any commutative ring `R`,
and construct concrete physical families of canonical transformations: phase-space rotations
(harmonic oscillator flows) and multi-dimensional canonical squeezing transformations.

## ii. Key results

- `canonicalSympForm` : the canonical symplectic bilinear 2-form on Hilbert phase space `X × X`.
- `isSymplecticForm_canonicalSympForm` : `canonicalSympForm` is a symplectic form.
- `hamiltonianVectorField` : the Hamiltonian vector field `sympDualCLM (dH)` on `X × X`.
- `hamiltonianVectorField_isSymplecticGradient` : `hamiltonianVectorField H` is the symplectic
  gradient of `H` with respect to `canonicalSympForm`.
- `poissonBracket_pullback_of_hasFDerivAt_symplectic` : nonlinear symplectomorphism invariance of
  the Poisson bracket `{f ∘ Φ, g ∘ Φ} = {f, g} ∘ Φ` on an arbitrary real Hilbert space.
- `deriv_hamiltonian_eq_zero_of_hamiltonEqOp` : instantaneous energy conservation `∂ₜ H = 0`.
- `deriv_observable_eq_zero_of_poissonBracket_eq_zero` : Noether-Poisson conservation law.
- `hamiltonEqOp_comp_symplecticCLE_iff` : canonical covariance of Hamilton's equations.
- `mem_symplecticGroup_iff_preserves_canonicalSympForm` : exact characterization of `Sp(2n, ℝ)`.
- `poissonBracket_pullback_symplecticGroup` : invariance of `{f, g}` under `S ∈ Sp(2n, ℝ)`.
- `symplecticPhaseCLE_measurePreserving_volume` : Liouville's theorem for `Sp(2n, ℝ)`.
- `symplecticGroupFinOneMulEquivSL2` : group isomorphism `Sp(2, R) ≃* SL(2, R)`.
- `phaseRotation` and `canonicalSqueeze` : physical 1-parameter subgroups in `Sp(2n, ℝ)`.

## iii. Table of contents

- A. The canonical symplectic form and Hamiltonian vector fields
- B. Symplectomorphisms and invariance of the Poisson bracket
- C. Conservation laws and canonical covariance of Hamilton's equations
- D. The real symplectic group Sp(2n, R) on Euclidean phase space
- E. Liouville's theorem and the isomorphism Sp(2, R) = SL(2, R)
- F. Physical examples of canonical transformations

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 8.
  [ref: arnold_mechanics]
* G. J. Sussman and J. Wisdom, *Structure and Interpretation of Classical Mechanics*, Chapter 5.
  [ref: sussman_wisdom_sicm]
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, Section 3.3.

-/

@[expose] public section

open InnerProductSpace Filter Matrix MeasureTheory Time KroneckerDelta
open scoped Topology ContDiff

namespace ClassicalMechanics

/-!

## A. The canonical symplectic form and Hamiltonian vector fields

-/

section HilbertPhaseSpace

section InnerProductForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The canonical symplectic 2-form on Hilbert phase space `X × X` (momentum first, position
second): `ω((p₁, q₁), (p₂, q₂)) = ⟪p₁, q₂⟫ - ⟪q₁, p₂⟫`. -/
noncomputable def canonicalSympForm : LinearMap.BilinForm ℝ (X × X) :=
  LinearMap.mk₂ ℝ (fun u v : X × X => ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ)
    (fun u₁ u₂ v => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
      ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
      ring)
    (fun u v₁ v₂ => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]
      ring)

/-- Evaluation formula for `canonicalSympForm`. -/
lemma canonicalSympForm_apply (u v : X × X) :
    canonicalSympForm u v = ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ := rfl

/-- The canonical symplectic 2-form is alternating: `ω(u, u) = 0`. -/
lemma canonicalSympForm_alt : LinearMap.BilinForm.IsAlt (canonicalSympForm (X := X)) := by
  intro u
  rw [canonicalSympForm_apply, real_inner_comm u.2 u.1, sub_self]

/-- The canonical symplectic 2-form is skew-symmetric: `ω(u, v) = -ω(v, u)`. -/
lemma canonicalSympForm_antisymm (u v : X × X) :
    canonicalSympForm u v = -canonicalSympForm v u := by
  rw [canonicalSympForm_apply, canonicalSympForm_apply, real_inner_comm v.1 u.2,
    real_inner_comm v.2 u.1]
  ring

/-- The canonical symplectic 2-form is non-degenerate on any real inner product space `X`. -/
lemma canonicalSympForm_nondegenerate :
    LinearMap.BilinForm.Nondegenerate (canonicalSympForm (X := X)) := by
  refine ⟨fun u hu => ?_, fun v hv => ?_⟩
  · have h1 := hu (0, u.1)
    have h2 := hu (u.2, 0)
    rw [canonicalSympForm_apply, inner_zero_right, sub_zero] at h1
    rw [canonicalSympForm_apply, inner_zero_right, zero_sub, neg_eq_zero] at h2
    exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)
  · have h1 := hv (0, v.1)
    have h2 := hv (v.2, 0)
    rw [canonicalSympForm_apply, inner_zero_left, zero_sub, neg_eq_zero] at h1
    rw [canonicalSympForm_apply, inner_zero_left, sub_zero] at h2
    exact Prod.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)

/-- For a real inner product space `E : Type`, `canonicalSympForm` satisfies `IsSymplecticForm`. -/
lemma isSymplecticForm_canonicalSympForm {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsSymplecticForm (canonicalSympForm (X := E)) :=
  ⟨canonicalSympForm_alt, canonicalSympForm_nondegenerate⟩

end InnerProductForm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Fundamental duality between `canonicalSympForm` and the symplectic Riesz map `sympDualCLM`:
`ω(sympDualCLM ℓ, v) = -ℓ(v)` for every covector `ℓ` and vector `v`. -/
lemma canonicalSympForm_sympDualCLM (ℓ : X × X →L[ℝ] ℝ) (v : X × X) :
    canonicalSympForm (sympDualCLM ℓ) v = -ℓ v := by
  rcases v with ⟨v₁, v₂⟩
  rw [canonicalSympForm_apply, sympDualCLM_apply, covector_apply_pair ℓ v₁ v₂, inner_neg_left]
  ring

/-- Uniqueness of the symplectic Riesz representative: if `ω(u, v) = -ℓ(v)` for all `v`, then
`u = sympDualCLM ℓ`. -/
lemma eq_sympDualCLM_of_canonicalSympForm (ℓ : X × X →L[ℝ] ℝ) {u : X × X}
    (hu : ∀ v : X × X, canonicalSympForm u v = -ℓ v) :
    u = sympDualCLM ℓ := by
  have hsub : ∀ v : X × X, canonicalSympForm (u - sympDualCLM ℓ) v = 0 := fun v => by
    rw [map_sub, LinearMap.sub_apply, hu v, canonicalSympForm_sympDualCLM, sub_self]
  exact sub_eq_zero.mp (canonicalSympForm_nondegenerate.1 _ hsub)

/-- The Hamiltonian vector field `X_H(p, q) = sympDualCLM (dH(p, q))` on phase space `X × X`. -/
noncomputable def hamiltonianVectorField (H : X → X → ℝ) (x : X × X) : X × X :=
  sympDualCLM (fderiv ℝ (Function.uncurry H) x)

/-- For a differentiable Hamiltonian `H`, `hamiltonianVectorField H (p, q)` equals
`(-∇_q H(p, q), ∇_p H(p, q))`. -/
lemma hamiltonianVectorField_eq (H : X → X → ℝ) (p q : X)
    (hH : DifferentiableAt ℝ (Function.uncurry H) (p, q)) :
    hamiltonianVectorField H (p, q) =
      (-gradient (fun q' => H p q') q, gradient (fun p' => H p' q) p) := by
  rw [hamiltonianVectorField, sympDualCLM_apply, dualFstCLM_fderiv_uncurry H p q hH,
    dualSndCLM_fderiv_uncurry H p q hH]

/-- The Hamiltonian vector field of any observable `H` is its symplectic gradient in the sense of
`PhyslibAlpha.ClassicalMechanics.MomentMap.Basic`. -/
lemma hamiltonianVectorField_isSymplecticGradient {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : E → E → ℝ) :
    IsSymplecticGradient (canonicalSympForm (X := E)) (Function.uncurry H)
      (hamiltonianVectorField H) := by
  intro x v
  exact canonicalSympForm_sympDualCLM (fderiv ℝ (Function.uncurry H) x) v

/-- Evaluating the canonical symplectic 2-form on two Hamiltonian vector fields recovers the
Poisson bracket: `ω(X_g, X_f) = {f, g}`. -/
lemma canonicalSympForm_hamiltonianVectorField (f g : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, q))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (p, q)) :
    canonicalSympForm (hamiltonianVectorField g (p, q)) (hamiltonianVectorField f (p, q)) =
      poissonBracket f g p q := by
  rw [hamiltonianVectorField, hamiltonianVectorField, canonicalSympForm_sympDualCLM,
    ← sympDualCLM_antisymm, poissonBracket_eq_fderiv_sympDualCLM f g p q hf hg]

/-!

## B. Symplectomorphisms and invariance of the Poisson bracket

-/

/-- Pullback of a phase-space observable `f : X → X → ℝ` along a phase-space transformation
`Φ : X × X → X × X`. -/
def pullbackObservable {Y : Type*} (Φ : Y × Y → Y × Y) (f : Y → Y → ℝ) : Y → Y → ℝ :=
  fun p q => f (Φ (p, q)).1 (Φ (p, q)).2

/-- Uncurrying a pulled-back observable gives ordinary function composition `uncurry f ∘ Φ`. -/
lemma uncurry_pullbackObservable {Y : Type*} (Φ : Y × Y → Y × Y) (f : Y → Y → ℝ) :
    Function.uncurry (pullbackObservable Φ f) = Function.uncurry f ∘ Φ := rfl

/-- A continuous linear equivalence `T : (X × X) ≃L[ℝ] (X × X)` is symplectic if it preserves the
canonical symplectic 2-form `canonicalSympForm`. -/
def IsSymplecticCLE (T : (X × X) ≃L[ℝ] (X × X)) : Prop :=
  ∀ u v : X × X, canonicalSympForm (T u) (T v) = canonicalSympForm u v

omit [CompleteSpace X] in
/-- The identity equivalence on phase space is symplectic. -/
lemma isSymplecticCLE_id : IsSymplecticCLE (ContinuousLinearEquiv.refl ℝ (X × X)) :=
  fun _ _ => rfl

omit [CompleteSpace X] in
/-- Composition of two linear symplectomorphisms is symplectic. -/
lemma IsSymplecticCLE.trans {T₁ T₂ : (X × X) ≃L[ℝ] (X × X)}
    (h₁ : IsSymplecticCLE T₁) (h₂ : IsSymplecticCLE T₂) :
    IsSymplecticCLE (T₁.trans T₂) := by
  intro u v
  exact (h₂ (T₁ u) (T₁ v)).trans (h₁ u v)

omit [CompleteSpace X] in
/-- The inverse of a linear symplectomorphism is symplectic. -/
lemma IsSymplecticCLE.symm {T : (X × X) ≃L[ℝ] (X × X)} (hT : IsSymplecticCLE T) :
    IsSymplecticCLE T.symm := by
  intro u v
  have h := hT (T.symm u) (T.symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Equivariance of `sympDualCLM` under a linear symplectomorphism `T`:
`sympDualCLM (ℓ ∘ T) = T⁻¹ (sympDualCLM ℓ)`. -/
lemma IsSymplecticCLE.sympDualCLM_comp {T : (X × X) ≃L[ℝ] (X × X)} (hT : IsSymplecticCLE T)
    (ℓ : X × X →L[ℝ] ℝ) :
    sympDualCLM (ℓ.comp (T : (X × X) →L[ℝ] (X × X))) = T.symm (sympDualCLM ℓ) := by
  refine (eq_sympDualCLM_of_canonicalSympForm (ℓ.comp (T : (X × X) →L[ℝ] (X × X)))
    fun v => ?_).symm
  rw [← hT (T.symm (sympDualCLM ℓ)) v, ContinuousLinearEquiv.apply_symm_apply,
    canonicalSympForm_sympDualCLM]
  rfl

/-- Pushforward form of `sympDualCLM` equivariance: `T (sympDualCLM (ℓ ∘ T)) = sympDualCLM ℓ`. -/
lemma IsSymplecticCLE.apply_sympDualCLM_comp {T : (X × X) ≃L[ℝ] (X × X)} (hT : IsSymplecticCLE T)
    (ℓ : X × X →L[ℝ] ℝ) :
    T (sympDualCLM (ℓ.comp (T : (X × X) →L[ℝ] (X × X)))) = sympDualCLM ℓ := by
  rw [hT.sympDualCLM_comp, ContinuousLinearEquiv.apply_symm_apply]

/-- Linear symplectomorphisms preserve the canonical symplectic pairing on phase-space covectors. -/
lemma IsSymplecticCLE.covector_sympDualCLM_comp {T : (X × X) ≃L[ℝ] (X × X)}
    (hT : IsSymplecticCLE T) (ℓ₁ ℓ₂ : X × X →L[ℝ] ℝ) :
    (ℓ₁.comp (T : (X × X) →L[ℝ] (X × X)))
        (sympDualCLM (ℓ₂.comp (T : (X × X) →L[ℝ] (X × X)))) =
      ℓ₁ (sympDualCLM ℓ₂) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hT.apply_sympDualCLM_comp]

/-- Pushforward of Hamiltonian vector fields under a (possibly nonlinear) local symplectomorphism
`Φ` whose Fréchet derivative `T` at `(p, q)` is a linear symplectomorphism. -/
lemma hamiltonianVectorField_pullback_of_hasFDerivAt_symplectic
    {Φ : X × X → X × X} {T : (X × X) ≃L[ℝ] (X × X)} (p q : X)
    (hΦ : HasFDerivAt Φ (T : (X × X) →L[ℝ] (X × X)) (p, q)) (hT : IsSymplecticCLE T)
    (H : X → X → ℝ) (hH : DifferentiableAt ℝ (Function.uncurry H) (Φ (p, q))) :
    T (hamiltonianVectorField (pullbackObservable Φ H) (p, q)) =
      hamiltonianVectorField H (Φ (p, q)) := by
  have hcomp : HasFDerivAt (Function.uncurry (pullbackObservable Φ H))
      ((fderiv ℝ (Function.uncurry H) (Φ (p, q))).comp (T : (X × X) →L[ℝ] (X × X))) (p, q) :=
    HasFDerivAt.comp (p, q) hH.hasFDerivAt hΦ
  rw [hamiltonianVectorField, hamiltonianVectorField, hcomp.fderiv, hT.apply_sympDualCLM_comp]

/-- Symplectic invariance of the Poisson bracket for arbitrary (possibly nonlinear) canonical
transformations on a real Hilbert space: if `Φ : X × X → X × X` has a symplectic invertible
Fréchet derivative `T` at `(p, q)`, then `{f ∘ Φ, g ∘ Φ}(p, q) = {f, g}(Φ(p, q))`. -/
theorem poissonBracket_pullback_of_hasFDerivAt_symplectic
    {Φ : X × X → X × X} {T : (X × X) ≃L[ℝ] (X × X)} (p q : X)
    (hΦ : HasFDerivAt Φ (T : (X × X) →L[ℝ] (X × X)) (p, q)) (hT : IsSymplecticCLE T)
    (f g : X → X → ℝ)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (Φ (p, q)))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (Φ (p, q))) :
    poissonBracket (pullbackObservable Φ f) (pullbackObservable Φ g) p q =
      poissonBracket f g (Φ (p, q)).1 (Φ (p, q)).2 := by
  have hf' : HasFDerivAt (Function.uncurry (pullbackObservable Φ f))
      ((fderiv ℝ (Function.uncurry f) (Φ (p, q))).comp (T : (X × X) →L[ℝ] (X × X))) (p, q) :=
    HasFDerivAt.comp (p, q) hf.hasFDerivAt hΦ
  have hg' : HasFDerivAt (Function.uncurry (pullbackObservable Φ g))
      ((fderiv ℝ (Function.uncurry g) (Φ (p, q))).comp (T : (X × X) →L[ℝ] (X × X))) (p, q) :=
    HasFDerivAt.comp (p, q) hg.hasFDerivAt hΦ
  rw [poissonBracket_eq_fderiv_sympDualCLM _ _ p q hf'.differentiableAt hg'.differentiableAt,
    hf'.fderiv, hg'.fderiv, hT.covector_sympDualCLM_comp,
    ← poissonBracket_eq_fderiv_sympDualCLM f g (Φ (p, q)).1 (Φ (p, q)).2 hf hg]

/-- Symplectic invariance of the Poisson bracket under any linear symplectomorphism
`T : (X × X) ≃L[ℝ] (X × X)` on a real Hilbert space. -/
theorem IsSymplecticCLE.poissonBracket_pullback {T : (X × X) ≃L[ℝ] (X × X)}
    (hT : IsSymplecticCLE T) (f g : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (T (p, q)))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (T (p, q))) :
    poissonBracket (pullbackObservable T f) (pullbackObservable T g) p q =
      poissonBracket f g (T (p, q)).1 (T (p, q)).2 :=
  poissonBracket_pullback_of_hasFDerivAt_symplectic p q
    (ContinuousLinearMap.hasFDerivAt (T : (X × X) →L[ℝ] (X × X))) hT f g hf hg

/-!

## C. Conservation laws and canonical covariance of Hamilton's equations

-/

/-- Pointwise real-time energy conservation: along a trajectory satisfying Hamilton's equations for
an autonomous Hamiltonian `H` at time `t`, `d/dt H(p(t), q(t)) = 0`. -/
theorem hasDerivAt_hamiltonian_eq_zero (H : X → X → ℝ) {p q : ℝ → X} {t : ℝ}
    (hp : HasDerivAt p (-gradient (fun q' => H (p t) q') (q t)) t)
    (hq : HasDerivAt q (gradient (fun p' => H p' (q t)) (p t)) t)
    (hH : DifferentiableAt ℝ (Function.uncurry H) (p t, q t)) :
    HasDerivAt (fun s => H (p s) (q s)) 0 t := by
  simpa only [poissonBracket_self] using hasDerivAt_comp_eq_poissonBracket H H hp hq hH

/-- Pointwise real-time Noether-Poisson conservation: if `{F, H} = 0` at `(p(t), q(t))` along a
Hamiltonian trajectory, then `d/dt F(p(t), q(t)) = 0`. -/
theorem hasDerivAt_observable_eq_zero_of_poissonBracket_eq_zero (H F : X → X → ℝ)
    {p q : ℝ → X} {t : ℝ}
    (hp : HasDerivAt p (-gradient (fun q' => H (p t) q') (q t)) t)
    (hq : HasDerivAt q (gradient (fun p' => H p' (q t)) (p t)) t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (p t, q t))
    (hcomm : poissonBracket F H (p t) (q t) = 0) :
    HasDerivAt (fun s => F (p s) (q s)) 0 t := by
  simpa only [hcomm] using hasDerivAt_comp_eq_poissonBracket H F hp hq hF

end HilbertPhaseSpace

section TimeHamiltonianFlows

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Instantaneous energy conservation along a `Time`-parameterized Hamiltonian flow: for any
time-independent Hamiltonian `H`, `∂ₜ (H(p(t), q(t))) = {H, H} = 0`. -/
theorem deriv_hamiltonian_eq_zero_of_hamiltonEqOp (H : X → X → ℝ) (p q : Time → X) (t : Time)
    (heq : hamiltonEqOp (fun _ => H) p q = 0)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hH : DifferentiableAt ℝ (Function.uncurry H) (p t, q t)) :
    ∂ₜ (fun s => H (p s) (q s)) t = 0 := by
  rw [deriv_comp_eq_poissonBracket (fun _ => H) p q H t heq hp hq hH, poissonBracket_self]

/-- Instantaneous Noether-Poisson conservation along a `Time`-parameterized Hamiltonian flow: if an
observable `F` Poisson-commutes with `H t` at `(p t, q t)`, then `∂ₜ (F(p(t), q(t))) = 0`. -/
theorem deriv_observable_eq_zero_of_poissonBracket_eq_zero (H : Time → X → X → ℝ)
    (p q : Time → X) (F : X → X → ℝ) (t : Time)
    (heq : hamiltonEqOp H p q = 0)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (p t, q t))
    (hcomm : poissonBracket F (H t) (p t) (q t) = 0) :
    ∂ₜ (fun s => F (p s) (q s)) t = 0 := by
  rw [deriv_comp_eq_poissonBracket H p q F t heq hp hq hF, hcomm]

/-- For a Hamiltonian differentiable along a trajectory `(p, q)`, vanishing of `hamiltonEqOp` is
equivalent to `(∂ₜ p t, ∂ₜ q t) = hamiltonianVectorField (H t) (p t, q t)` for all `t`. -/
lemma hamiltonEqOp_eq_zero_iff_deriv_eq_hamiltonianVectorField (H : Time → X → X → ℝ)
    (p q : Time → X)
    (hH : ∀ t, DifferentiableAt ℝ (Function.uncurry (H t)) (p t, q t)) :
    hamiltonEqOp H p q = 0 ↔
      ∀ t, (∂ₜ p t, ∂ₜ q t) = hamiltonianVectorField (H t) (p t, q t) := by
  rw [hamiltonEqOp_eq_zero_iff_hamiltons_equations]
  constructor
  · rintro ⟨hq', hp'⟩ t
    rw [hamiltonianVectorField_eq (H t) (p t) (q t) (hH t)]
    exact Prod.ext (hp' t) (hq' t)
  · intro h
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have ht := h t
      rw [hamiltonianVectorField_eq (H t) (p t) (q t) (hH t)] at ht
      exact congrArg Prod.snd ht
    · have ht := h t
      rw [hamiltonianVectorField_eq (H t) (p t) (q t) (hH t)] at ht
      exact congrArg Prod.fst ht

omit [CompleteSpace X] in
/-- Time derivative of a phase-space trajectory transformed by a continuous linear map
`T : (X × X) →L[ℝ] (X × X)`. -/
lemma timeDeriv_comp_clm (T : (X × X) →L[ℝ] (X × X)) (p q : Time → X) (t : Time)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t) :
    (∂ₜ (fun s => (T (p s, q s)).1) t, ∂ₜ (fun s => (T (p s, q s)).2) t) =
      T (∂ₜ p t, ∂ₜ q t) := by
  have hγ : HasFDerivAt (fun s => (p s, q s)) ((fderiv ℝ p t).prod (fderiv ℝ q t)) t :=
    hp.hasFDerivAt.prodMk hq.hasFDerivAt
  have hTγ : HasFDerivAt (fun s => T (p s, q s))
      (T.comp ((fderiv ℝ p t).prod (fderiv ℝ q t))) t :=
    (ContinuousLinearMap.hasFDerivAt T).comp t hγ
  have h1 : HasFDerivAt (fun s => (T (p s, q s)).1)
      ((ContinuousLinearMap.fst ℝ X X).comp (T.comp ((fderiv ℝ p t).prod (fderiv ℝ q t)))) t :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ X X)).comp t hTγ
  have h2 : HasFDerivAt (fun s => (T (p s, q s)).2)
      ((ContinuousLinearMap.snd ℝ X X).comp (T.comp ((fderiv ℝ p t).prod (fderiv ℝ q t)))) t :=
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ X X)).comp t hTγ
  apply Prod.ext
  · dsimp only
    rw [Time.deriv_eq, h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ← Time.deriv_eq]
  · dsimp only
    rw [Time.deriv_eq, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', ← Time.deriv_eq]

/-- Canonical covariance of Hamilton's equations under a linear symplectomorphism `T`: a trajectory
`t ↦ T (p t, q t)` solves Hamilton's equations for `H` if and only if `t ↦ (p t, q t)` solves
Hamilton's equations for the pulled-back Hamiltonian `t ↦ H t ∘ T`. -/
theorem hamiltonEqOp_comp_symplecticCLE_iff {T : (X × X) ≃L[ℝ] (X × X)} (hT : IsSymplecticCLE T)
    (H : Time → X → X → ℝ) (p q : Time → X)
    (hp : ∀ t, DifferentiableAt ℝ p t) (hq : ∀ t, DifferentiableAt ℝ q t)
    (hH : ∀ t, DifferentiableAt ℝ (Function.uncurry (H t)) (T (p t, q t))) :
    hamiltonEqOp H (fun t => (T (p t, q t)).1) (fun t => (T (p t, q t)).2) = 0 ↔
      hamiltonEqOp (fun t => pullbackObservable T (H t)) p q = 0 := by
  have hH_eta : ∀ t, DifferentiableAt ℝ (Function.uncurry (H t))
      ((T (p t, q t)).1, (T (p t, q t)).2) := hH
  have hH' : ∀ t, DifferentiableAt ℝ (Function.uncurry (pullbackObservable T (H t))) (p t, q t) :=
    fun t =>
      (HasFDerivAt.comp (p t, q t) (hH t).hasFDerivAt
        (ContinuousLinearMap.hasFDerivAt (T : (X × X) →L[ℝ] (X × X)))).differentiableAt
  rw [hamiltonEqOp_eq_zero_iff_deriv_eq_hamiltonianVectorField H
        (fun t => (T (p t, q t)).1) (fun t => (T (p t, q t)).2) hH_eta,
    hamiltonEqOp_eq_zero_iff_deriv_eq_hamiltonianVectorField _ p q hH']
  refine forall_congr' fun t => ?_
  have hdt := timeDeriv_comp_clm (T : (X × X) →L[ℝ] (X × X)) p q t (hp t) (hq t)
  have hpush : T (hamiltonianVectorField (pullbackObservable T (H t)) (p t, q t)) =
      hamiltonianVectorField (H t) (T (p t, q t)) :=
    hamiltonianVectorField_pullback_of_hasFDerivAt_symplectic (p t) (q t)
      (ContinuousLinearMap.hasFDerivAt (T : (X × X) →L[ℝ] (X × X))) hT (H t) (hH t)
  change (∂ₜ (fun s => ((T : (X × X) →L[ℝ] (X × X)) (p s, q s)).1) t,
      ∂ₜ (fun s => ((T : (X × X) →L[ℝ] (X × X)) (p s, q s)).2) t) =
      hamiltonianVectorField (H t) (T (p t, q t)) ↔ _
  rw [hdt]
  change T (∂ₜ p t, ∂ₜ q t) = hamiltonianVectorField (H t) (T (p t, q t)) ↔ _
  rw [← hpush]
  exact T.injective.eq_iff

end TimeHamiltonianFlows

/-!

## D. The real symplectic group Sp(2n, R) on Euclidean phase space

-/

section EuclideanSymplecticGroup

section PhaseSpaceCoordinates

variable {ι : Type*} [Fintype ι]

/-- Linear equivalence identifying Euclidean phase space
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` with `ι ⊕ ι → ℝ` (left = momentum, right = position). -/
def phaseSpaceToSumLinearEquiv (ι : Type*) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun x := Sum.elim (WithLp.ofLp x.1) (WithLp.ofLp x.2)
  map_add' x y := by
    funext i
    cases i <;> rfl
  map_smul' c x := by
    funext i
    cases i <;> rfl
  invFun v := (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr))
  left_inv x := by
    ext i <;> rfl
  right_inv v := by
    funext i
    cases i <;> rfl

/-- Continuous linear equivalence identifying Euclidean phase space with `ι ⊕ ι → ℝ`. -/
noncomputable def phaseSpaceToSum (ι : Type*) [Fintype ι] :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃L[ℝ] (ι ⊕ ι → ℝ) :=
  (phaseSpaceToSumLinearEquiv ι).toContinuousLinearEquiv

/-- Evaluating `phaseSpaceToSum` on a momentum index `Sum.inl i`. -/
@[simp]
lemma phaseSpaceToSum_apply_inl (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    phaseSpaceToSum ι x (Sum.inl i) = x.1 i := rfl

/-- Evaluating `phaseSpaceToSum` on a position index `Sum.inr i`. -/
@[simp]
lemma phaseSpaceToSum_apply_inr (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    phaseSpaceToSum ι x (Sum.inr i) = x.2 i := rfl

/-- Action of a `(2n × 2n)` real matrix `M` on Euclidean phase space
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
noncomputable def phaseMatrixCLM (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (phaseSpaceToSum ι).symm.toContinuousLinearMap.comp
    ((Matrix.mulVecLin M).toContinuousLinearMap.comp
      (phaseSpaceToSum ι).toContinuousLinearMap)

/-- Evaluating `phaseMatrixCLM M` in sum coordinates gives matrix-vector multiplication `M *ᵥ _`. -/
@[simp]
lemma phaseSpaceToSum_phaseMatrixCLM (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    phaseSpaceToSum ι (phaseMatrixCLM M x) = M *ᵥ phaseSpaceToSum ι x := by
  simp only [phaseMatrixCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]

end PhaseSpaceCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expressing `canonicalSympForm` on Euclidean phase space via the standard symplectic matrix
`Matrix.J ι ℝ`: `ω(u, v) = (J *ᵥ u) ⬝ᵥ v`. -/
lemma canonicalSympForm_eq_dotProduct_J (u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    canonicalSympForm u v =
      dotProduct (Matrix.J ι ℝ *ᵥ phaseSpaceToSum ι u) (phaseSpaceToSum ι v) := by
  rw [canonicalSympForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  have hJu : Matrix.J ι ℝ *ᵥ phaseSpaceToSum ι u =
      Sum.elim (-WithLp.ofLp u.2) (WithLp.ofLp u.1) := by
    change Matrix.fromBlocks (0 : Matrix ι ι ℝ) (-1) 1 0 *ᵥ
        Sum.elim (WithLp.ofLp u.1) (WithLp.ofLp u.2) = _
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hJu]
  change (∑ i : ι, v.2 i * u.1 i) - (∑ i : ι, v.1 i * u.2 i) =
    dotProduct (Sum.elim (-WithLp.ofLp u.2) (WithLp.ofLp u.1))
      (Sum.elim (WithLp.ofLp v.1) (WithLp.ofLp v.2))
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib]
  have h1 : ∑ i : ι, v.2 i * u.1 i = ∑ i : ι, u.1 i * v.2 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i : ι, v.1 i * u.2 i = ∑ i : ι, u.2 i * v.1 i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]
  ring

/-- Pullback formula for `canonicalSympForm` under a matrix `M`:
`ω(M u, M v) = ((Mᵀ * J * M) *ᵥ u) ⬝ᵥ v`. -/
lemma canonicalSympForm_phaseMatrixCLM (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    canonicalSympForm (phaseMatrixCLM M u) (phaseMatrixCLM M v) =
      dotProduct ((Mᵀ * Matrix.J ι ℝ * M) *ᵥ phaseSpaceToSum ι u) (phaseSpaceToSum ι v) := by
  rw [canonicalSympForm_eq_dotProduct_J, phaseSpaceToSum_phaseMatrixCLM,
    phaseSpaceToSum_phaseMatrixCLM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Exact characterization of the real symplectic group `Sp(2n, ℝ)`: a matrix `M` lies in
`Matrix.symplecticGroup ι ℝ` if and only if its phase-space action preserves `canonicalSympForm`. -/
theorem mem_symplecticGroup_iff_preserves_canonicalSympForm (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    M ∈ Matrix.symplecticGroup ι ℝ ↔
      ∀ u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        canonicalSympForm (phaseMatrixCLM M u) (phaseMatrixCLM M v) =
          canonicalSympForm u v := by
  rw [SymplecticGroup.mem_iff']
  constructor
  · intro hM u v
    rw [canonicalSympForm_phaseMatrixCLM, hM, canonicalSympForm_eq_dotProduct_J]
  · intro h
    ext i j
    have hij := h ((phaseSpaceToSum ι).symm (Pi.single j (1 : ℝ)))
      ((phaseSpaceToSum ι).symm (Pi.single i (1 : ℝ)))
    rw [canonicalSympForm_phaseMatrixCLM, canonicalSympForm_eq_dotProduct_J,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hij
    simpa only [Matrix.mulVec_single, Matrix.col_apply, dotProduct_single, Pi.smul_apply,
      op_smul_eq_smul, one_smul, mul_one] using hij

/-- The linear symplectomorphism `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ≃L[ℝ] _` induced by a
symplectic matrix `S ∈ Sp(2n, ℝ)`. -/
noncomputable def symplecticPhaseCLE (S : Matrix.symplecticGroup ι ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃L[ℝ]
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (phaseMatrixCLM (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
    (phaseMatrixCLM ((S⁻¹ : Matrix.symplecticGroup ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
    (ContinuousLinearMap.ext fun x => by
      apply (phaseSpaceToSum ι).injective
      change phaseSpaceToSum ι (phaseMatrixCLM (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
          (phaseMatrixCLM ((S⁻¹ : Matrix.symplecticGroup ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) x)) =
        phaseSpaceToSum ι x
      rw [phaseSpaceToSum_phaseMatrixCLM, phaseSpaceToSum_phaseMatrixCLM, Matrix.mulVec_mulVec]
      have hmul : (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
          ((S⁻¹ : Matrix.symplecticGroup ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
      rw [hmul, Matrix.one_mulVec])
    (ContinuousLinearMap.ext fun x => by
      apply (phaseSpaceToSum ι).injective
      change phaseSpaceToSum ι (phaseMatrixCLM
          ((S⁻¹ : Matrix.symplecticGroup ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
          (phaseMatrixCLM (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) x)) =
        phaseSpaceToSum ι x
      rw [phaseSpaceToSum_phaseMatrixCLM, phaseSpaceToSum_phaseMatrixCLM, Matrix.mulVec_mulVec]
      have hmul : ((S⁻¹ : Matrix.symplecticGroup ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
          (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      rw [hmul, Matrix.one_mulVec])

/-- Evaluating `symplecticPhaseCLE S` agrees with `phaseMatrixCLM S`. -/
@[simp]
lemma symplecticPhaseCLE_apply (S : Matrix.symplecticGroup ι ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    symplecticPhaseCLE S x = phaseMatrixCLM (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) x := rfl

/-- Evaluating `symplecticPhaseCLE S` in sum coordinates gives `S *ᵥ _`. -/
lemma phaseSpaceToSum_symplecticPhaseCLE (S : Matrix.symplecticGroup ι ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    phaseSpaceToSum ι (symplecticPhaseCLE S x) =
      (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ phaseSpaceToSum ι x :=
  phaseSpaceToSum_phaseMatrixCLM (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) x

/-- The identity symplectic matrix acts as the identity equivalence on phase space. -/
lemma symplecticPhaseCLE_one :
    symplecticPhaseCLE (1 : Matrix.symplecticGroup ι ℝ) =
      ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
  refine ContinuousLinearEquiv.coe_injective (ContinuousLinearMap.ext fun x => ?_)
  apply (phaseSpaceToSum ι).injective
  change phaseSpaceToSum ι (symplecticPhaseCLE (1 : Matrix.symplecticGroup ι ℝ) x) =
    phaseSpaceToSum ι x
  rw [phaseSpaceToSum_symplecticPhaseCLE]
  change (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ phaseSpaceToSum ι x = phaseSpaceToSum ι x
  rw [Matrix.one_mulVec]

/-- Composition law for the action of `Sp(2n, ℝ)` on Euclidean phase space. -/
lemma symplecticPhaseCLE_mul (S₁ S₂ : Matrix.symplecticGroup ι ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    symplecticPhaseCLE (S₁ * S₂) x = symplecticPhaseCLE S₁ (symplecticPhaseCLE S₂ x) := by
  apply (phaseSpaceToSum ι).injective
  rw [phaseSpaceToSum_symplecticPhaseCLE, phaseSpaceToSum_symplecticPhaseCLE,
    phaseSpaceToSum_symplecticPhaseCLE, Matrix.mulVec_mulVec]
  rfl

/-- Inverse law for the action of `Sp(2n, ℝ)` on Euclidean phase space. -/
lemma symplecticPhaseCLE_inv (S : Matrix.symplecticGroup ι ℝ) :
    symplecticPhaseCLE S⁻¹ = (symplecticPhaseCLE S).symm :=
  ContinuousLinearEquiv.coe_injective (ContinuousLinearMap.ext fun _ => rfl)

/-- Every element `S ∈ Sp(2n, ℝ)` induces a linear symplectomorphism of Euclidean phase space. -/
theorem isSymplecticCLE_symplecticPhaseCLE (S : Matrix.symplecticGroup ι ℝ) :
    IsSymplecticCLE (symplecticPhaseCLE S) :=
  (mem_symplecticGroup_iff_preserves_canonicalSympForm (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).mp S.2

/-- Symplectic invariance of the canonical Poisson bracket under `S ∈ Sp(2n, ℝ)`:
`{f ∘ S, g ∘ S}(p, q) = {f, g}(S(p, q))`. -/
theorem poissonBracket_pullback_symplecticGroup (S : Matrix.symplecticGroup ι ℝ)
    (f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (p q : EuclideanSpace ℝ ι)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (symplecticPhaseCLE S (p, q)))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (symplecticPhaseCLE S (p, q))) :
    poissonBracket (pullbackObservable (symplecticPhaseCLE S) f)
        (pullbackObservable (symplecticPhaseCLE S) g) p q =
      poissonBracket f g (symplecticPhaseCLE S (p, q)).1 (symplecticPhaseCLE S (p, q)).2 :=
  (isSymplecticCLE_symplecticPhaseCLE S).poissonBracket_pullback f g p q hf hg

/-- Canonical covariance of Hamilton's equations under `S ∈ Sp(2n, ℝ)`. -/
theorem hamiltonEqOp_comp_symplecticGroup_iff {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Matrix.symplecticGroup κ ℝ)
    (H : Time → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℝ)
    (p q : Time → EuclideanSpace ℝ κ)
    (hp : ∀ t, DifferentiableAt ℝ p t) (hq : ∀ t, DifferentiableAt ℝ q t)
    (hH : ∀ t, DifferentiableAt ℝ (Function.uncurry (H t)) (symplecticPhaseCLE S (p t, q t))) :
    hamiltonEqOp H (fun t => (symplecticPhaseCLE S (p t, q t)).1)
        (fun t => (symplecticPhaseCLE S (p t, q t)).2) = 0 ↔
      hamiltonEqOp (fun t => pullbackObservable (symplecticPhaseCLE S) (H t)) p q = 0 :=
  hamiltonEqOp_comp_symplecticCLE_iff (isSymplecticCLE_symplecticPhaseCLE S) H p q hp hq hH

/-- A symplectic transformation `S ∈ Sp(2n, ℝ)` preserves the canonical position-momentum Poisson
bracket relations `{Qᵢ, Pⱼ} = δᵢⱼ`. -/
theorem poissonBracket_canonical_position_momentum (S : Matrix.symplecticGroup ι ℝ) (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (pullbackObservable (symplecticPhaseCLE S) (fun _ q' => q' i))
        (pullbackObservable (symplecticPhaseCLE S) (fun p' _ => p' j)) p q = δ[i, j] := by
  let Lq : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  let Lp : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  have hQ : DifferentiableAt ℝ (Function.uncurry (fun (_ : EuclideanSpace ℝ ι)
      (q' : EuclideanSpace ℝ ι) => q' i)) (symplecticPhaseCLE S (p, q)) := Lq.differentiableAt
  have hP : DifferentiableAt ℝ (Function.uncurry (fun (p' : EuclideanSpace ℝ ι)
      (_ : EuclideanSpace ℝ ι) => p' j)) (symplecticPhaseCLE S (p, q)) := Lp.differentiableAt
  rw [poissonBracket_pullback_symplecticGroup S _ _ p q hQ hP, poissonBracket_position_momentum]

/-- A symplectic transformation `S ∈ Sp(2n, ℝ)` preserves the canonical position-position Poisson
bracket relations `{Qᵢ, Qⱼ} = 0`. -/
theorem poissonBracket_canonical_position_position (S : Matrix.symplecticGroup ι ℝ) (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (pullbackObservable (symplecticPhaseCLE S) (fun _ q' => q' i))
        (pullbackObservable (symplecticPhaseCLE S) (fun _ q' => q' j)) p q = 0 := by
  let Lqi : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  let Lqj : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  have hQi : DifferentiableAt ℝ (Function.uncurry (fun (_ : EuclideanSpace ℝ ι)
      (q' : EuclideanSpace ℝ ι) => q' i)) (symplecticPhaseCLE S (p, q)) := Lqi.differentiableAt
  have hQj : DifferentiableAt ℝ (Function.uncurry (fun (_ : EuclideanSpace ℝ ι)
      (q' : EuclideanSpace ℝ ι) => q' j)) (symplecticPhaseCLE S (p, q)) := Lqj.differentiableAt
  rw [poissonBracket_pullback_symplecticGroup S _ _ p q hQi hQj, poissonBracket_position_position]

/-- A symplectic transformation `S ∈ Sp(2n, ℝ)` preserves the canonical momentum-momentum Poisson
bracket relations `{Pᵢ, Pⱼ} = 0`. -/
theorem poissonBracket_canonical_momentum_momentum (S : Matrix.symplecticGroup ι ℝ) (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (pullbackObservable (symplecticPhaseCLE S) (fun p' _ => p' i))
        (pullbackObservable (symplecticPhaseCLE S) (fun p' _ => p' j)) p q = 0 := by
  let Lpi : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  let Lpj : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  have hPi : DifferentiableAt ℝ (Function.uncurry (fun (p' : EuclideanSpace ℝ ι)
      (_ : EuclideanSpace ℝ ι) => p' i)) (symplecticPhaseCLE S (p, q)) := Lpi.differentiableAt
  have hPj : DifferentiableAt ℝ (Function.uncurry (fun (p' : EuclideanSpace ℝ ι)
      (_ : EuclideanSpace ℝ ι) => p' j)) (symplecticPhaseCLE S (p, q)) := Lpj.differentiableAt
  rw [poissonBracket_pullback_symplecticGroup S _ _ p q hPi hPj, poissonBracket_momentum_momentum]

/-!

## E. Liouville's theorem and the isomorphism Sp(2, R) = SL(2, R)

-/

/-- Every real symplectic matrix has exact determinant `1`. -/
theorem symplecticGroup_det_eq_one (S : Matrix.symplecticGroup ι ℝ) :
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).det = 1 :=
  SymplecticGroup.det_eq_one S.2

/-- Every real symplectic matrix has unit determinant magnitude `|det S| = 1`. -/
theorem symplecticGroup_abs_det_eq_one (S : Matrix.symplecticGroup ι ℝ) :
    |(S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).det| = 1 := by
  rw [symplecticGroup_det_eq_one, abs_one]

/-- The induced phase-space linear operator `symplecticPhaseCLE S` has exact determinant `1`. -/
theorem linearMap_det_symplecticPhaseCLE (S : Matrix.symplecticGroup ι ℝ) :
    LinearMap.det (symplecticPhaseCLE S).toLinearEquiv.toLinearMap = 1 := by
  have hconj :
      (symplecticPhaseCLE S).toLinearEquiv.toLinearMap =
        ((phaseSpaceToSumLinearEquiv ι).symm : _ →ₗ[ℝ] _).comp
          ((Matrix.mulVecLin (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).comp
            ((phaseSpaceToSumLinearEquiv ι).symm.symm : _ →ₗ[ℝ] _)) := by
    refine LinearMap.ext fun x => ?_
    apply (phaseSpaceToSum ι).injective
    change phaseSpaceToSum ι (symplecticPhaseCLE S x) =
      phaseSpaceToSum ι ((phaseSpaceToSumLinearEquiv ι).symm
        ((S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ phaseSpaceToSumLinearEquiv ι x))
    rw [phaseSpaceToSum_symplecticPhaseCLE]
    exact ((phaseSpaceToSumLinearEquiv ι).apply_symm_apply _).symm
  rw [hconj, LinearMap.det_conj (Matrix.mulVecLin (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
      (phaseSpaceToSumLinearEquiv ι).symm,
    Matrix.det_mulVecLin, symplecticGroup_det_eq_one]

omit [DecidableEq ι] in
/-- The canonical product Lebesgue measure `volume` on Euclidean phase space
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` is an additive Haar measure. -/
lemma isAddHaarMeasure_volume_phaseSpace :
    (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).IsAddHaarMeasure := by
  have h : Measure.map
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) volume = volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).map_eq
  rw [← h]
  infer_instance

/-- Liouville's theorem (pushforward measure form): every linear canonical transformation
`S ∈ Sp(2n, ℝ)` preserves every additive Haar measure `μ` on Euclidean phase space. -/
theorem symplecticPhaseCLE_measurePreserving (S : Matrix.symplecticGroup ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (symplecticPhaseCLE S) μ μ := by
  refine ⟨(symplecticPhaseCLE S).continuous.measurable, ?_⟩
  have hdet : LinearMap.det (symplecticPhaseCLE S).toLinearEquiv.toLinearMap ≠ 0 := by
    rw [linearMap_det_symplecticPhaseCLE]
    exact one_ne_zero
  change Measure.map (symplecticPhaseCLE S).toLinearEquiv.toLinearMap μ = μ
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet, linearMap_det_symplecticPhaseCLE,
    inv_one, abs_one, ENNReal.ofReal_one, one_smul]

/-- Liouville's theorem for Lebesgue volume on Euclidean phase space: every linear canonical
transformation `S ∈ Sp(2n, ℝ)` is volume-preserving. -/
theorem symplecticPhaseCLE_measurePreserving_volume (S : Matrix.symplecticGroup ι ℝ) :
    MeasurePreserving (symplecticPhaseCLE S)
      (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) volume := by
  have : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_phaseSpace
  exact symplecticPhaseCLE_measurePreserving S volume

/-- Liouville's theorem (image volume form): for every subset `s` of Euclidean phase space and every
`S ∈ Sp(2n, ℝ)`, `volume (S '' s) = volume s`. -/
theorem symplecticPhaseCLE_volume_image (S : Matrix.symplecticGroup ι ℝ)
    (s : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    volume (symplecticPhaseCLE S '' s) = volume s := by
  have : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_phaseSpace
  rw [Measure.addHaar_image_continuousLinearEquiv]
  change ENNReal.ofReal |LinearMap.det (symplecticPhaseCLE S).toLinearEquiv.toLinearMap| *
      volume s = volume s
  rw [linearMap_det_symplecticPhaseCLE, abs_one, ENNReal.ofReal_one, one_mul]

/-- Liouville's theorem (preimage volume form): for every subset `s` of Euclidean phase space and
every `S ∈ Sp(2n, ℝ)`, `volume (S ⁻¹' s) = volume s`. -/
theorem symplecticPhaseCLE_volume_preimage (S : Matrix.symplecticGroup ι ℝ)
    (s : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    volume (symplecticPhaseCLE S ⁻¹' s) = volume s := by
  have : (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_phaseSpace
  rw [Measure.addHaar_preimage_continuousLinearEquiv, ← symplecticPhaseCLE_inv]
  change ENNReal.ofReal |LinearMap.det (symplecticPhaseCLE S⁻¹).toLinearEquiv.toLinearMap| *
      volume s = volume s
  rw [linearMap_det_symplecticPhaseCLE, abs_one, ENNReal.ofReal_one, one_mul]

end EuclideanSymplecticGroup

section Symplectic2D

variable {R : Type*} [CommRing R]

/-- Determinant formula for a `(Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1)` matrix over any commutative
ring `R`. -/
lemma det_finOneSum (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    M.det = M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
  rw [← Matrix.det_reindex_self finSumFinEquiv M, Matrix.det_fin_two]
  rfl

/-- In 2D (`n = 1`), a matrix over any commutative ring `R` is symplectic if and only if its
determinant equals `1`: `Sp(2, R) = SL(2, R)`. -/
theorem mem_symplecticGroup_finOne_iff_det_eq_one
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    M ∈ Matrix.symplecticGroup (Fin 1) R ↔ M.det = 1 := by
  have hM : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M).symm
  rw [hM, SymplecticGroup.fromBlocks_mem_iff, ← hM, det_finOneSum]
  constructor
  · rintro ⟨_, _, h3⟩
    have h00 := congrFun (congrFun h3 0) 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.of_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at h00
    rw [mul_comm (M (Sum.inl 0) (Sum.inr 0)) (M (Sum.inr 0) (Sum.inl 0))]
    exact h00
  · intro hdet
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
        Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact mul_comm _ _
    · ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
        Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact mul_comm _ _
    · ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        Matrix.of_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      rw [mul_comm (M (Sum.inr 0) (Sum.inl 0)) (M (Sum.inl 0) (Sum.inr 0))]
      exact hdet

/-- Multiplicative group isomorphism between `Sp(2, R)` (indexed by `Fin 1 ⊕ Fin 1`) and
`SL(Fin 1 ⊕ Fin 1, R)` over any commutative ring `R`. -/
def symplecticGroupFinOneMulEquivSLSum (R : Type*) [CommRing R] :
    Matrix.symplecticGroup (Fin 1) R ≃* Matrix.SpecialLinearGroup (Fin 1 ⊕ Fin 1) R where
  toFun S := ⟨S.1, (mem_symplecticGroup_finOne_iff_det_eq_one S.1).mp S.2⟩
  invFun S := ⟨S.1, (mem_symplecticGroup_finOne_iff_det_eq_one S.1).mpr S.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Multiplicative group isomorphism `Sp(2, R) ≃* SL(2, R)` over any commutative ring `R`. -/
def symplecticGroupFinOneMulEquivSL2 (R : Type*) [CommRing R] :
    Matrix.symplecticGroup (Fin 1) R ≃* Matrix.SpecialLinearGroup (Fin 2) R :=
  (symplecticGroupFinOneMulEquivSLSum R).trans
    (Matrix.SpecialLinearGroup.reindex R finSumFinEquiv)

/-- In 2D real phase space (`Sp(2, ℝ)`), a real `2 × 2` block matrix is symplectic if and only if
its determinant equals `1`. -/
theorem mem_symplecticGroup_finOne_real_iff_det_eq_one
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    M ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ M.det = 1 :=
  mem_symplecticGroup_finOne_iff_det_eq_one M

end Symplectic2D

/-!

## F. Physical examples of canonical transformations

-/

section PhysicalExamples

/-- Phase-space rotation matrix by angle `θ` in 2D phase space (the time-evolution flow of a
unit-frequency 1D harmonic oscillator). -/
noncomputable def phaseRotationMatrix (θ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (Real.cos θ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (-(Real.sin θ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (Real.sin θ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (Real.cos θ • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Every 2D phase-space rotation lies in `Sp(2, ℝ)`. -/
lemma phaseRotationMatrix_mem_symplecticGroup (θ : ℝ) :
    phaseRotationMatrix θ ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [mem_symplecticGroup_finOne_iff_det_eq_one, det_finOneSum]
  simp only [phaseRotationMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, neg_mul, sub_neg_eq_add]
  simpa only [sq] using Real.cos_sq_add_sin_sq θ

/-- The phase-space rotation group element `R(θ) ∈ Sp(2, ℝ)`. -/
noncomputable def phaseRotation (θ : ℝ) : Matrix.symplecticGroup (Fin 1) ℝ :=
  ⟨phaseRotationMatrix θ, phaseRotationMatrix_mem_symplecticGroup θ⟩

/-- Phase-space rotations form a 1-parameter subgroup of `Sp(2, ℝ)`:
`R(θ₁ + θ₂) = R(θ₁) * R(θ₂)`. -/
theorem phaseRotation_add (θ₁ θ₂ : ℝ) :
    phaseRotation (θ₁ + θ₂) = phaseRotation θ₁ * phaseRotation θ₂ := by
  apply Subtype.ext
  change phaseRotationMatrix (θ₁ + θ₂) = phaseRotationMatrix θ₁ * phaseRotationMatrix θ₂
  rw [phaseRotationMatrix, phaseRotationMatrix, phaseRotationMatrix, Matrix.fromBlocks_multiply]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.cos_add]
      ring
    | inr j =>
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.sin_add]
      ring
  | inr i =>
    cases j with
    | inl j =>
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.sin_add]
    | inr j =>
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.cos_add]
      ring

/-- The unit-frequency 1D harmonic oscillator Hamiltonian `H(p, q) = (p₀² + q₀²) / 2` is strictly
invariant under the canonical phase-space rotation flow `R(θ) ∈ Sp(2, ℝ)`. -/
theorem harmonicOscillator_invariant_under_phaseRotation (θ : ℝ)
    (p q : EuclideanSpace ℝ (Fin 1)) :
    let x' := symplecticPhaseCLE (phaseRotation θ) (p, q)
    ((x'.1 0) ^ 2 + (x'.2 0) ^ 2) / 2 = ((p 0) ^ 2 + (q 0) ^ 2) / 2 := by
  dsimp only
  have hp' : (symplecticPhaseCLE (phaseRotation θ) (p, q)).1 0 =
      Real.cos θ * p 0 - Real.sin θ * q 0 := by
    have h := congrFun (phaseSpaceToSum_symplecticPhaseCLE (phaseRotation θ) (p, q)) (Sum.inl 0)
    rw [phaseSpaceToSum_apply_inl] at h
    rw [h]
    change (phaseRotationMatrix θ *ᵥ Sum.elim (WithLp.ofLp p) (WithLp.ofLp q)) (Sum.inl 0) = _
    rw [phaseRotationMatrix, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Function.comp_apply, Sum.elim_inr, smul_eq_mul, neg_mul]
    ring
  have hq' : (symplecticPhaseCLE (phaseRotation θ) (p, q)).2 0 =
      Real.sin θ * p 0 + Real.cos θ * q 0 := by
    have h := congrFun (phaseSpaceToSum_symplecticPhaseCLE (phaseRotation θ) (p, q)) (Sum.inr 0)
    rw [phaseSpaceToSum_apply_inr] at h
    rw [h]
    change (phaseRotationMatrix θ *ᵥ Sum.elim (WithLp.ofLp p) (WithLp.ofLp q)) (Sum.inr 0) = _
    rw [phaseRotationMatrix, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inr, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Function.comp_apply, Sum.elim_inl, smul_eq_mul]
  rw [hp', hq']
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (p 0), sq_nonneg (q 0)]

/-- Canonical squeezing matrix `diag(λ I, λ⁻¹ I)` on `2n`-dimensional phase space scaling momenta
by `λ` and positions by `λ⁻¹`. -/
noncomputable def canonicalSqueezeMatrix (ι : Type*) [DecidableEq ι] (lam : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (lam • (1 : Matrix ι ι ℝ)) 0 0 (lam⁻¹ • (1 : Matrix ι ι ℝ))

/-- For any nonzero scale factor `lam ≠ 0`, the canonical squeezing matrix lies in `Sp(2n, ℝ)`. -/
lemma canonicalSqueezeMatrix_mem_symplecticGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : lam ≠ 0) :
    canonicalSqueezeMatrix ι lam ∈ Matrix.symplecticGroup ι ℝ := by
  rw [canonicalSqueezeMatrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_zero, Matrix.zero_mul,
    sub_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hlam,
    one_smul]

/-- The canonical squeezing element `diag(λ I, λ⁻¹ I) ∈ Sp(2n, ℝ)` for `λ ≠ 0`. -/
noncomputable def canonicalSqueeze {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (hlam : lam ≠ 0) : Matrix.symplecticGroup ι ℝ :=
  ⟨canonicalSqueezeMatrix ι lam, canonicalSqueezeMatrix_mem_symplecticGroup hlam⟩

/-- Action of `canonicalSqueeze` on phase-space states: `(p, q) ↦ (λ • p, λ⁻¹ • q)`. -/
theorem symplecticPhaseCLE_canonicalSqueeze {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (hlam : lam ≠ 0) (p q : EuclideanSpace ℝ ι) :
    symplecticPhaseCLE (canonicalSqueeze lam hlam) (p, q) = (lam • p, lam⁻¹ • q) := by
  apply (phaseSpaceToSum ι).injective
  rw [phaseSpaceToSum_symplecticPhaseCLE]
  change canonicalSqueezeMatrix ι lam *ᵥ Sum.elim (WithLp.ofLp p) (WithLp.ofLp q) =
    Sum.elim (WithLp.ofLp (lam • p)) (WithLp.ofLp (lam⁻¹ • q))
  rw [canonicalSqueezeMatrix, Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i =>
    simp only [Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul]
    rfl
  | inr i =>
    simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, zero_add, Pi.smul_apply, smul_eq_mul]
    rfl

end PhysicalExamples

end ClassicalMechanics
