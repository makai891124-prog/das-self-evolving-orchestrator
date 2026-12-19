/-
Copyright (c) 2026 Phase 9 Theoretical Physics Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xinghan Formalization Architect
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-!

# The Jacobi identity for the Poisson bracket

Coordinate-free proof of the Jacobi identity and Poisson's theorem for `poissonBracket` on any
real Hilbert space.

## i. Overview

On phase space `X × X` over an arbitrary real Hilbert space `X`, the Poisson bracket
`{f, g} = ⟪∂_q f, ∂_p g⟫ - ⟪∂_p f, ∂_q g⟫` can be written coordinate-freely via the canonical
symplectic Riesz operator `sympDualCLM : (X × X →L[ℝ] ℝ) →L[ℝ] X × X` sending a covector `ℓ` to
`(-∇_q ℓ, ∇_p ℓ)`. For differentiable observables `f, g`, `{f, g}(p, q) = df(p, q)(sympDualCLM (dg(p, q)))`.

When `f, g, h` are `C^2` at `(p, q)`, differentiating `{g, h}` via the product rule for continuous
linear map application yields an explicit second-derivative formula for `{f, {g, h}}`. Summing
cyclically over `(f, g, h)` cancels every second Fréchet derivative term by Schwarz's theorem
(`ContDiffAt.isSymmSndFDerivAt`). As an immediate corollary, Poisson's theorem shows that the
Poisson bracket of two local constants of motion is again a constant of motion.

## ii. Key results

- `sympDualCLM` : the canonical symplectic Riesz map `(X × X →L[ℝ] ℝ) →L[ℝ] X × X`.
- `sympDualCLM_antisymm` : antisymmetry of the canonical symplectic pairing on covectors.
- `poissonBracket_eq_fderiv_sympDualCLM` : coordinate-free expression of `poissonBracket`.
- `hasFDerivAt_poissonBracket` : the Fréchet derivative of `{g, h}` for `C^2` observables.
- `poissonBracket_jacobi` : the Jacobi identity `{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`.
- `poisson_theorem` : the Poisson bracket of two local integrals of motion commutes with `H`.

## iii. Table of contents

- A. The canonical symplectic Riesz map
- B. Coordinate-free representation of the Poisson bracket
- C. Fréchet derivative of a Poisson bracket
- D. The Jacobi identity and Poisson's theorem

## iv. References

* G. J. Sussman and J. Wisdom, "Structure and Interpretation of Classical Mechanics", Section 3.2.
  [ref: sussman_wisdom_sicm]
* R. Abraham and J. E. Marsden, "Foundations of Mechanics", Section 3.3.

-/

@[expose] public section

open InnerProductSpace Filter
open scoped Topology ContDiff

namespace ClassicalMechanics

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-!

## A. The canonical symplectic Riesz map

-/

/-- The momentum-component Riesz representative of a covector on phase space `X × X`. -/
noncomputable def dualFstCLM : (X × X →L[ℝ] ℝ) →L[ℝ] X :=
  ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ X (X × X) ℝ).flip (ContinuousLinearMap.inl ℝ X X))

/-- The position-component Riesz representative of a covector on phase space `X × X`. -/
noncomputable def dualSndCLM : (X × X →L[ℝ] ℝ) →L[ℝ] X :=
  ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ X (X × X) ℝ).flip (ContinuousLinearMap.inr ℝ X X))

/-- The canonical symplectic Riesz map sending a phase-space covector `ℓ` to the Hamiltonian
vector `(-dualSndCLM ℓ, dualFstCLM ℓ)`. -/
noncomputable def sympDualCLM : (X × X →L[ℝ] ℝ) →L[ℝ] X × X :=
  (-dualSndCLM).prod dualFstCLM

lemma dualFstCLM_apply (ℓ : X × X →L[ℝ] ℝ) :
    dualFstCLM ℓ = (toDual ℝ X).symm (ℓ.comp (ContinuousLinearMap.inl ℝ X X)) := rfl

lemma dualSndCLM_apply (ℓ : X × X →L[ℝ] ℝ) :
    dualSndCLM ℓ = (toDual ℝ X).symm (ℓ.comp (ContinuousLinearMap.inr ℝ X X)) := rfl

lemma sympDualCLM_apply (ℓ : X × X →L[ℝ] ℝ) :
    sympDualCLM ℓ = (-dualSndCLM ℓ, dualFstCLM ℓ) := rfl

/-- Evaluation of a phase-space covector on a pair `(u, v)` splits into inner products with its
momentum and position Riesz representatives. -/
lemma covector_apply_pair (ℓ : X × X →L[ℝ] ℝ) (u v : X) :
    ℓ (u, v) = ⟪dualFstCLM ℓ, u⟫_ℝ + ⟪dualSndCLM ℓ, v⟫_ℝ := by
  have hsplit : (u, v) = ContinuousLinearMap.inl ℝ X X u + ContinuousLinearMap.inr ℝ X X v := by
    ext <;> simp
  rw [hsplit, map_add]
  have h1 : ℓ (ContinuousLinearMap.inl ℝ X X u) = ⟪dualFstCLM ℓ, u⟫_ℝ := by
    rw [dualFstCLM_apply, ← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h2 : ℓ (ContinuousLinearMap.inr ℝ X X v) = ⟪dualSndCLM ℓ, v⟫_ℝ := by
    rw [dualSndCLM_apply, ← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [h1, h2]

/-- The pairing `(ℓ₁, ℓ₂) ↦ ℓ₁ (sympDualCLM ℓ₂)` equals the symplectic inner-product difference. -/
lemma covector_sympDualCLM (ℓ₁ ℓ₂ : X × X →L[ℝ] ℝ) :
    ℓ₁ (sympDualCLM ℓ₂) =
      ⟪dualSndCLM ℓ₁, dualFstCLM ℓ₂⟫_ℝ - ⟪dualFstCLM ℓ₁, dualSndCLM ℓ₂⟫_ℝ := by
  rw [sympDualCLM_apply, covector_apply_pair, inner_neg_right]
  ring

/-- The canonical symplectic pairing on phase-space covectors is antisymmetric. -/
lemma sympDualCLM_antisymm (ℓ₁ ℓ₂ : X × X →L[ℝ] ℝ) :
    ℓ₁ (sympDualCLM ℓ₂) = -ℓ₂ (sympDualCLM ℓ₁) := by
  rw [covector_sympDualCLM, covector_sympDualCLM,
    real_inner_comm (dualSndCLM ℓ₂) (dualFstCLM ℓ₁),
    real_inner_comm (dualFstCLM ℓ₂) (dualSndCLM ℓ₁)]
  ring

/-!

## B. Coordinate-free representation of the Poisson bracket

-/

/-- The momentum-component Riesz representative of the joint Fréchet derivative of `uncurry f`
equals the partial momentum gradient of `f`. -/
lemma dualFstCLM_fderiv_uncurry (f : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, q)) :
    dualFstCLM (fderiv ℝ (Function.uncurry f) (p, q)) = gradient (fun p' => f p' q) p := by
  have hinl : HasFDerivAt (fun p' : X => (p', q)) (ContinuousLinearMap.inl ℝ X X) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const q p)
  have hcomp : HasFDerivAt (fun p' : X => f p' q)
      ((fderiv ℝ (Function.uncurry f) (p, q)).comp (ContinuousLinearMap.inl ℝ X X)) p := by
    exact HasFDerivAt.comp (f := fun p' : X => (p', q)) p hf.hasFDerivAt hinl
  rw [gradient, hcomp.fderiv, dualFstCLM_apply]

/-- The position-component Riesz representative of the joint Fréchet derivative of `uncurry f`
equals the partial position gradient of `f`. -/
lemma dualSndCLM_fderiv_uncurry (f : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, q)) :
    dualSndCLM (fderiv ℝ (Function.uncurry f) (p, q)) = gradient (fun q' => f p q') q := by
  have hinr : HasFDerivAt (fun q' : X => (p, q')) (ContinuousLinearMap.inr ℝ X X) q :=
    (hasFDerivAt_const p q).prodMk (hasFDerivAt_id q)
  have hcomp : HasFDerivAt (fun q' : X => f p q')
      ((fderiv ℝ (Function.uncurry f) (p, q)).comp (ContinuousLinearMap.inr ℝ X X)) q := by
    exact HasFDerivAt.comp (f := fun q' : X => (p, q')) q hf.hasFDerivAt hinr
  rw [gradient, hcomp.fderiv, dualSndCLM_apply]

/-- Coordinate-free formula for the Poisson bracket of jointly differentiable observables. -/
lemma poissonBracket_eq_fderiv_sympDualCLM (f g : X → X → ℝ) (p q : X)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, q))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (p, q)) :
    poissonBracket f g p q =
      fderiv ℝ (Function.uncurry f) (p, q)
        (sympDualCLM (fderiv ℝ (Function.uncurry g) (p, q))) := by
  rw [covector_sympDualCLM, dualFstCLM_fderiv_uncurry f p q hf,
    dualSndCLM_fderiv_uncurry f p q hf, dualFstCLM_fderiv_uncurry g p q hg,
    dualSndCLM_fderiv_uncurry g p q hg, poissonBracket]

/-!

## C. Fréchet derivative of a Poisson bracket

-/

/-- A `C^2` function at a point is differentiable on a neighborhood of that point. -/
lemma eventually_differentiableAt_of_contDiffAt_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y := by
  filter_upwards [hφ.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

/-- The Fréchet derivative of `uncurry (poissonBracket g h)` at `(p, q)` for `C^2` observables. -/
lemma hasFDerivAt_poissonBracket (g h : X → X → ℝ) (p q : X)
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (p, q))
    (hh : ContDiffAt ℝ 2 (Function.uncurry h) (p, q)) :
    HasFDerivAt (Function.uncurry (poissonBracket g h))
      ((fderiv ℝ (Function.uncurry g) (p, q)).comp
          (sympDualCLM.comp (fderiv ℝ (fderiv ℝ (Function.uncurry h)) (p, q))) +
        ((fderiv ℝ (fderiv ℝ (Function.uncurry g)) (p, q)).flip
          (sympDualCLM (fderiv ℝ (Function.uncurry h) (p, q)))))
      (p, q) := by
  have hev : Function.uncurry (poissonBracket g h) =ᶠ[𝓝 (p, q)]
      fun x : X × X => fderiv ℝ (Function.uncurry g) x
        (sympDualCLM (fderiv ℝ (Function.uncurry h) x)) := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt_two hg,
      eventually_differentiableAt_of_contDiffAt_two hh] with x hxg hxh
    exact poissonBracket_eq_fderiv_sympDualCLM g h x.1 x.2 hxg hxh
  have hdg : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (p, q) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdh : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry h)) (p, q) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymp : HasFDerivAt (fun x : X × X => sympDualCLM (fderiv ℝ (Function.uncurry h) x))
      (sympDualCLM.comp (fderiv ℝ (fderiv ℝ (Function.uncurry h)) (p, q))) (p, q) :=
    (ContinuousLinearMap.hasFDerivAt (sympDualCLM (X := X))).comp (p, q) hdh.hasFDerivAt
  have hclm := hdg.hasFDerivAt.clm_apply hsymp
  exact hclm.congr_of_eventuallyEq hev

/-- Expression of a nested Poisson bracket `{f, {g, h}}` in terms of the second Fréchet
derivatives of `g` and `h` evaluated on the Hamiltonian vectors of `f`, `g`, and `h`. -/
lemma poissonBracket_nested_eq_sndFDeriv (f g h : X → X → ℝ) (p q : X)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (p, q))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (p, q))
    (hh : ContDiffAt ℝ 2 (Function.uncurry h) (p, q)) :
    poissonBracket f (poissonBracket g h) p q =
      fderiv ℝ (fderiv ℝ (Function.uncurry h)) (p, q)
          (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q)))
          (sympDualCLM (fderiv ℝ (Function.uncurry g) (p, q))) -
        fderiv ℝ (fderiv ℝ (Function.uncurry g)) (p, q)
          (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q)))
          (sympDualCLM (fderiv ℝ (Function.uncurry h) (p, q))) := by
  have hgh := hasFDerivAt_poissonBracket g h p q hg hh
  rw [poissonBracket_antisymm f (poissonBracket g h) p q,
    poissonBracket_eq_fderiv_sympDualCLM (poissonBracket g h) f p q
      hgh.differentiableAt (hf.differentiableAt (by simp)),
    hgh.fderiv]
  change -((fderiv ℝ (Function.uncurry g) (p, q))
      (sympDualCLM (fderiv ℝ (fderiv ℝ (Function.uncurry h)) (p, q)
        (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q))))) +
      (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (p, q))
        (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q)))
        (sympDualCLM (fderiv ℝ (Function.uncurry h) (p, q)))) = _
  rw [sympDualCLM_antisymm (fderiv ℝ (Function.uncurry g) (p, q))
    (fderiv ℝ (fderiv ℝ (Function.uncurry h)) (p, q)
      (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q))))]
  ring

/-!

## D. The Jacobi identity and Poisson's theorem

-/

/-- The Jacobi identity for the classical Poisson bracket on an arbitrary real Hilbert space:
for any three observables `f, g, h` that are `C^2` at `(p, q)`,
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`. -/
lemma poissonBracket_jacobi (f g h : X → X → ℝ) (p q : X)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (p, q))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (p, q))
    (hh : ContDiffAt ℝ 2 (Function.uncurry h) (p, q)) :
    poissonBracket f (poissonBracket g h) p q +
      poissonBracket g (poissonBracket h f) p q +
      poissonBracket h (poissonBracket f g) p q = 0 := by
  rw [poissonBracket_nested_eq_sndFDeriv f g h p q hf hg hh,
    poissonBracket_nested_eq_sndFDeriv g h f p q hg hh hf,
    poissonBracket_nested_eq_sndFDeriv h f g p q hh hf hg]
  have hsymF := (hf.isSymmSndFDerivAt (by simp)).eq
    (sympDualCLM (fderiv ℝ (Function.uncurry g) (p, q)))
    (sympDualCLM (fderiv ℝ (Function.uncurry h) (p, q)))
  have hsymG := (hg.isSymmSndFDerivAt (by simp)).eq
    (sympDualCLM (fderiv ℝ (Function.uncurry h) (p, q)))
    (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q)))
  have hsymH := (hh.isSymmSndFDerivAt (by simp)).eq
    (sympDualCLM (fderiv ℝ (Function.uncurry f) (p, q)))
    (sympDualCLM (fderiv ℝ (Function.uncurry g) (p, q)))
  linarith

/-- If an observable vanishes in a neighborhood of `(p, q)`, its Poisson bracket with any
observable vanishes at `(p, q)`. -/
lemma poissonBracket_eq_zero_of_eventually_zero_right (f g : X → X → ℝ) (p q : X)
    (hg : ∀ᶠ x in 𝓝 (p, q), g x.1 x.2 = 0) :
    poissonBracket f g p q = 0 := by
  have h0 : HasFDerivAt (fun _ : X × X => (0 : ℝ)) (0 : X × X →L[ℝ] ℝ) (p, q) :=
    hasFDerivAt_const (0 : ℝ) (p, q)
  have hg_has : HasFDerivAt (Function.uncurry g) (0 : X × X →L[ℝ] ℝ) (p, q) :=
    h0.congr_of_eventuallyEq hg
  rw [poissonBracket, ← dualFstCLM_fderiv_uncurry g p q hg_has.differentiableAt,
    ← dualSndCLM_fderiv_uncurry g p q hg_has.differentiableAt, hg_has.fderiv,
    map_zero, map_zero, inner_zero_right, inner_zero_right, sub_self]

/-- Poisson's theorem: if two `C^2` observables `f` and `g` Poisson-commute with a `C^2`
Hamiltonian `H` on a neighborhood of `(p, q)`, then their Poisson bracket `{f, g}` also
Poisson-commutes with `H` at `(p, q)`. -/
lemma poisson_theorem (f g H : X → X → ℝ) (p q : X)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (p, q))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (p, q))
    (hH : ContDiffAt ℝ 2 (Function.uncurry H) (p, q))
    (hfH : ∀ᶠ x in 𝓝 (p, q), poissonBracket f H x.1 x.2 = 0)
    (hgH : ∀ᶠ x in 𝓝 (p, q), poissonBracket g H x.1 x.2 = 0) :
    poissonBracket (poissonBracket f g) H p q = 0 := by
  have hjac := poissonBracket_jacobi f g H p q hf hg hH
  have h1 : poissonBracket f (poissonBracket g H) p q = 0 :=
    poissonBracket_eq_zero_of_eventually_zero_right f (poissonBracket g H) p q hgH
  have h2 : poissonBracket g (poissonBracket H f) p q = 0 := by
    refine poissonBracket_eq_zero_of_eventually_zero_right g (poissonBracket H f) p q ?_
    filter_upwards [hfH] with x hx
    rw [poissonBracket_antisymm H f x.1 x.2, hx, neg_zero]
  rw [poissonBracket_antisymm (poissonBracket f g) H p q]
  linarith

end ClassicalMechanics
