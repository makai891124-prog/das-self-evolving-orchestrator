/-
Copyright (c) 2026 Phase 9 Theoretical Physics Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xinghan Formalization Architect
-/
module

public import Physlib.Particles.StandardModel.GaugeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!

# The Pati-Salam gauge group and Standard Model embeddings

Formalization of the Pati-Salam gauge group `SU(4) × SU(2) × SU(2)`, its `ℤ₂` central quotient,
and the exact embeddings of `StandardModel.GaugeGroupℤ₃` and `StandardModel.GaugeGroupℤ₆`.

## i. Overview

In the Pati-Salam model, the unquotiented gauge group is `SU(4) × SU(2)_L × SU(2)_R`. The
unquotiented Standard Model gauge group `SU(3) × SU(2) × U(1)` maps into it via

`(h, g, α) ↦ (blockdiag (α h, α⁻³), g, diag (α³, α⁻³))`.

We prove that the kernel of this homomorphism is precisely `StandardModel.gaugeGroupℤ₃SubGroup`,
inducing an injective homomorphism `embedSMℤ₃ : StandardModel.GaugeGroupℤ₃ →* GaugeGroupI`. We
further construct the central `ℤ₂` subgroup `{(1, 1, 1), (-1, -1, -1)}` of `GaugeGroupI`, define
the quotient `GaugeGroupℤ₂`, prove that the exact preimage of `gaugeGroupℤ₂SubGroup` under `inclSM`
is `StandardModel.gaugeGroupℤ₆SubGroup`, and deduce an injective homomorphism
`embedSMℤ₆Toℤ₂ : StandardModel.GaugeGroupℤ₆ →* GaugeGroupℤ₂`.

## ii. Key results

- `PatiSalam.GaugeGroupI` : the unquotiented Pati-Salam gauge group `SU(4) × SU(2) × SU(2)`.
- `PatiSalam.inclSM` : the group homomorphism `StandardModel.GaugeGroupI →* PatiSalam.GaugeGroupI`.
- `PatiSalam.inclSM_ker` : the kernel of `inclSM` equals `StandardModel.gaugeGroupℤ₃SubGroup`.
- `PatiSalam.embedSMℤ₃` and `PatiSalam.embedSMℤ₃_injective` : injective embedding of `GaugeGroupℤ₃`.
- `PatiSalam.gaugeGroupℤ₂SubGroup` and `PatiSalam.GaugeGroupℤ₂` : the `ℤ₂` central subgroup and quotient.
- `PatiSalam.comap_gaugeGroupℤ₂SubGroup_inclSM` : exact preimage equals `StandardModel.gaugeGroupℤ₆SubGroup`.
- `PatiSalam.sm_ℤ₆_factor_through_gaugeGroupℤ₂SubGroup` : factorization of the `ℤ₆` subgroup.
- `PatiSalam.embedSMℤ₆Toℤ₂` and `PatiSalam.embedSMℤ₆Toℤ₂_injective` : injective embedding of
  `StandardModel.GaugeGroupℤ₆` into `PatiSalam.GaugeGroupℤ₂`.

## iii. Table of contents

- A. The unquotiented Pati-Salam gauge group
- B. Block-diagonal embedding into `SU(4)` and `inclSM`
- C. The kernel of `inclSM` and embedding of `StandardModel.GaugeGroupℤ₃`
- D. The central `ℤ₂` quotient and embedding of `StandardModel.GaugeGroupℤ₆`

## iv. References

* J. C. Baez and J. Huerta, *The Algebra of Grand Unified Theories*, p. 54.
  https://math.ucr.edu/home/baez/guts.pdf [ref: baez_guts_notes]
* D. Tong, *Line Operators in the Standard Model*, sections 1 and 3.
  https://arxiv.org/pdf/1705.01853 [ref: tong_line_operators_sm]
* Footnote 10 of https://arxiv.org/pdf/2201.07245 [ref: arxiv_2201_07245]

-/

@[expose] public section

namespace PatiSalam

open Matrix Complex

/-!

## A. The unquotiented Pati-Salam gauge group

-/

/-- The unquotiented Pati-Salam gauge group `SU(4) × SU(2) × SU(2)`. -/
abbrev GaugeGroupI : Type :=
  specialUnitaryGroup (Fin 4) ℂ × specialUnitaryGroup (Fin 2) ℂ × specialUnitaryGroup (Fin 2) ℂ

namespace GaugeGroupI

/-- Projection to the color-lepton `SU(4)` factor. -/
def toSU4 : GaugeGroupI →* specialUnitaryGroup (Fin 4) ℂ where
  toFun g := g.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection to the left weak `SU(2)_L` factor. -/
def toSU2L : GaugeGroupI →* specialUnitaryGroup (Fin 2) ℂ where
  toFun g := g.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection to the right weak `SU(2)_R` factor. -/
def toSU2R : GaugeGroupI →* specialUnitaryGroup (Fin 2) ℂ where
  toFun g := g.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

@[ext]
lemma ext {g g' : GaugeGroupI} (h4 : toSU4 g = toSU4 g')
    (h2L : toSU2L g = toSU2L g') (h2R : toSU2R g = toSU2R g') : g = g' :=
  Prod.ext h4 (Prod.ext h2L h2R)

end GaugeGroupI

/-!

## B. Block-diagonal embedding into `SU(4)` and `inclSM`

-/

/-- The `4 × 4` block-diagonal matrix `blockdiag (a • h, b)` built from a `3 × 3` matrix `h`
and scalars `a, b : ℂ`. -/
noncomputable def blockDiagMat (h : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
    (Matrix.fromBlocks (a • h) 0 0 (Matrix.of fun (_ _ : Fin 1) => b))

lemma blockDiagMat_one : blockDiagMat (1 : Matrix (Fin 3) (Fin 3) ℂ) 1 1 = 1 := by
  unfold blockDiagMat
  have h1 : (Matrix.of fun (_ _ : Fin 1) => (1 : ℂ)) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j; simp
  rw [one_smul, h1, Matrix.fromBlocks_one, map_one]

lemma blockDiagMat_mul (h₁ h₂ : Matrix (Fin 3) (Fin 3) ℂ) (a₁ a₂ b₁ b₂ : ℂ) :
    blockDiagMat h₁ a₁ b₁ * blockDiagMat h₂ a₂ b₂ =
      blockDiagMat (h₁ * h₂) (a₁ * a₂) (b₁ * b₂) := by
  unfold blockDiagMat
  rw [← map_mul, Matrix.fromBlocks_multiply]
  congr 1
  ext i j
  cases i <;> cases j
  · simp [Matrix.mul_smul, mul_smul, Matrix.mul_apply]; ring
  · simp
  · simp
  · simp [Matrix.mul_apply]

lemma blockDiagMat_conjTranspose (h : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    (blockDiagMat h a b)ᴴ = blockDiagMat hᴴ (star a) (star b) := by
  unfold blockDiagMat
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (a • h) 0 0 (Matrix.of fun (_ _ : Fin 1) => b)))ᴴ =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (star a • hᴴ) 0 0 (Matrix.of fun (_ _ : Fin 1) => star b))
  rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_smul]

lemma blockDiagMat_det (h : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    (blockDiagMat h a b).det = a ^ 3 * h.det * b := by
  unfold blockDiagMat
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (a • h) 0 0 (Matrix.of fun (_ _ : Fin 1) => b))).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_unique (Matrix.of fun (_ _ : Fin 1) => b)]
  simp

/-- The group homomorphism `SU(3) × U(1) →* SU(4)` sending `(h, α)` to
`blockdiag (α h, α⁻³)`. -/
noncomputable def blockDiagSU4 :
    specialUnitaryGroup (Fin 3) ℂ × unitary ℂ →* specialUnitaryGroup (Fin 4) ℂ where
  toFun p :=
    ⟨blockDiagMat p.1.1 (p.2 : ℂ) (star ((p.2 : ℂ) ^ 3)), by
      rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
      have hp1 : p.1.1 ∈ unitaryGroup (Fin 3) ℂ := p.1.2.1
      have hdet : p.1.1.det = 1 := p.1.2.2
      have hu1 : star (p.2 : ℂ) * (p.2 : ℂ) = 1 := p.2.2.1
      have hu3 : star ((p.2 : ℂ) ^ 3) * (p.2 : ℂ) ^ 3 = 1 := by
        rw [star_pow]
        calc
          star (p.2 : ℂ) ^ 3 * (p.2 : ℂ) ^ 3 = (star (p.2 : ℂ) * (p.2 : ℂ)) ^ 3 := by ring
          _ = 1 := by rw [hu1, one_pow]
      have hu3' : (p.2 : ℂ) ^ 3 * star ((p.2 : ℂ) ^ 3) = 1 := by
        rw [mul_comm]; exact hu3
      constructor
      · rw [Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose, blockDiagMat_mul,
          ← Matrix.star_eq_conjTranspose, (mem_unitaryGroup_iff'.mp hp1), hu1, star_star, hu3',
          blockDiagMat_one]
      · rw [blockDiagMat_det, hdet, mul_one, hu3']⟩
  map_one' := by
    apply Subtype.ext
    simpa using blockDiagMat_one
  map_mul' p q := by
    apply Subtype.ext
    change blockDiagMat (p.1.1 * q.1.1) ((p.2 : ℂ) * (q.2 : ℂ))
        (star (((p.2 : ℂ) * (q.2 : ℂ)) ^ 3)) =
      blockDiagMat p.1.1 (p.2 : ℂ) (star ((p.2 : ℂ) ^ 3)) *
        blockDiagMat q.1.1 (q.2 : ℂ) (star ((q.2 : ℂ) ^ 3))
    rw [blockDiagMat_mul, mul_pow, star_mul, mul_comm (star ((q.2 : ℂ) ^ 3))]

/-- The group homomorphism from the Standard Model gauge group `SU(3) × SU(2) × U(1)` into the
Pati-Salam gauge group `SU(4) × SU(2) × SU(2)`, taking `(h, g, α)` to
`(blockdiag (α h, α⁻³), g, diag (α³, α⁻³))`. -/
noncomputable def inclSM : StandardModel.GaugeGroupI →* GaugeGroupI where
  toFun x := (blockDiagSU4 (x.1, x.2.2), x.2.1, StandardModel.GaugeGroupI.diagSU2 (x.2.2 ^ 3))
  map_one' := by
    apply GaugeGroupI.ext
    · exact blockDiagSU4.map_one
    · rfl
    · simp [GaugeGroupI.toSU2R]
  map_mul' x y := by
    apply GaugeGroupI.ext
    · exact blockDiagSU4.map_mul (x.1, x.2.2) (y.1, y.2.2)
    · rfl
    · simp [GaugeGroupI.toSU2R, mul_pow]

/-- Extracting scalar equality from `blockDiagMat h a b = scalar (Fin 4) c`. -/
lemma eq_of_blockDiagMat_eq_scalar {h : Matrix (Fin 3) (Fin 3) ℂ} {a b c : ℂ}
    (H : blockDiagMat h a b = Matrix.scalar (Fin 4) c) :
    a • h = Matrix.scalar (Fin 3) c ∧ b = c := by
  have H' : Matrix.fromBlocks (a • h) 0 0 (Matrix.of fun (_ _ : Fin 1) => b) =
      Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Matrix.scalar (Fin 4) c) := by
    rw [← H]
    change _ = Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (Matrix.reindex finSumFinEquiv finSumFinEquiv _)
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  constructor
  · ext i j
    have hij := congrArg (fun M => M (Sum.inl i) (Sum.inl j)) H'
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Equiv.symm_symm] at hij
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply, finSumFinEquiv.injective.eq_iff] using hij
  · have h0 := congrArg (fun M => M (Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 1))) H'
    simpa [Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply] using h0

/-!

## C. The kernel of `inclSM` and embedding of `StandardModel.GaugeGroupℤ₃`

-/

/-- Helper: a unitary scalar `u` with `u ^ n = 1` defines an `n`-th root of unity. -/
noncomputable def rootOfUnitaryPowEqOne {n : ℕ} [NeZero n] (u : unitary ℂ)
    (hu : (u : ℂ) ^ n = 1) : rootsOfUnity n ℂ :=
  ⟨Units.mk0 (u : ℂ) (left_ne_zero_of_mul_eq_one u.2.2), by
    rw [mem_rootsOfUnity']
    simpa using hu⟩

/-- The kernel of `inclSM` is equal to `StandardModel.gaugeGroupℤ₃SubGroup`. -/
lemma inclSM_ker : inclSM.ker = StandardModel.gaugeGroupℤ₃SubGroup := by
  ext ⟨h, g, u⟩
  rw [MonoidHom.mem_ker, StandardModel.mem_gaugeGroupℤ₃SubGroup_iff]
  constructor
  · intro hker
    have h4 : (blockDiagSU4 (h, u)).1 = (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
      congrArg (fun x => (GaugeGroupI.toSU4 x).1) hker
    have h2L : g = 1 := congrArg GaugeGroupI.toSU2L hker
    have h2R : StandardModel.GaugeGroupI.diagSU2 (u ^ 3) = 1 :=
      congrArg GaugeGroupI.toSU2R hker
    have hu3 : (u : ℂ) ^ 3 = 1 := by
      have h00 := congrArg
        (fun M : specialUnitaryGroup (Fin 2) ℂ => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h2R
      rw [StandardModel.GaugeGroupI.diagSU2_coe] at h00
      simpa using h00
    have h4' : blockDiagMat h.1 (u : ℂ) (star ((u : ℂ) ^ 3)) = Matrix.scalar (Fin 4) 1 := by
      simpa [blockDiagSU4] using h4
    have hh_eq : (u : ℂ) • h.1 = Matrix.scalar (Fin 3) 1 :=
      (eq_of_blockDiagMat_eq_scalar h4').1
    let α : rootsOfUnity 3 ℂ := rootOfUnitaryPowEqOne u hu3
    refine ⟨α, ?_⟩
    apply StandardModel.GaugeGroupI.ext
    · apply Subtype.ext
      change Matrix.scalar (Fin 3) (((α : ℂˣ) : ℂ) ^ 2) = h.1
      have hα : ((α : ℂˣ) : ℂ) = (u : ℂ) := rfl
      rw [hα]
      calc
        Matrix.scalar (Fin 3) ((u : ℂ) ^ 2)
            = ((u : ℂ) ^ 2) • Matrix.scalar (Fin 3) 1 := by
              ext i j
              simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
        _ = ((u : ℂ) ^ 2) • ((u : ℂ) • h.1) := by rw [← hh_eq]
        _ = ((u : ℂ) ^ 3) • h.1 := by rw [smul_smul]; ring_nf
        _ = h.1 := by rw [hu3, one_smul]
    · apply Subtype.ext
      rw [h2L]
      change Matrix.scalar (Fin 2) (star ((u : ℂ) ^ 3)) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [hu3, star_one]
      simp
    · apply Subtype.ext
      rfl
  · rintro ⟨α, hα⟩
    have hα3 : ((α : ℂˣ) : ℂ) ^ 3 = 1 := by
      simpa using (mem_rootsOfUnity' 3 (α : ℂˣ)).mp α.prop
    have hh : h = StandardModel.gaugeGroupℤ₆SU3OfRoot (StandardModel.gaugeGroupℤ₃RootToℤ₆Root α) :=
      (congrArg StandardModel.GaugeGroupI.toSU3 hα).symm
    have hg : g = StandardModel.gaugeGroupℤ₆SU2OfRoot (StandardModel.gaugeGroupℤ₃RootToℤ₆Root α) :=
      (congrArg StandardModel.GaugeGroupI.toSU2 hα).symm
    have hu : u = StandardModel.gaugeGroupℤ₆UnitaryOfRoot (StandardModel.gaugeGroupℤ₃RootToℤ₆Root α) :=
      (congrArg StandardModel.GaugeGroupI.toU1 hα).symm
    have hu_coe : (u : ℂ) = ((α : ℂˣ) : ℂ) := by rw [hu]; rfl
    apply GaugeGroupI.ext
    · apply Subtype.ext
      change blockDiagMat h.1 (u : ℂ) (star ((u : ℂ) ^ 3)) = 1
      rw [hh, hu_coe, hα3, star_one]
      have h3 : ((α : ℂˣ) : ℂ) • (StandardModel.gaugeGroupℤ₆SU3OfRoot
          (StandardModel.gaugeGroupℤ₃RootToℤ₆Root α)).1 = 1 := by
        rw [StandardModel.gaugeGroupℤ₆SU3OfRoot_eq_mul_id, smul_smul]
        have : ((α : ℂˣ) : ℂ) * ((α : ℂˣ) : ℂ) ^ 2 = 1 := by
          calc
            ((α : ℂˣ) : ℂ) * ((α : ℂˣ) : ℂ) ^ 2 = ((α : ℂˣ) : ℂ) ^ 3 := by ring
            _ = 1 := hα3
        change (((α : ℂˣ) : ℂ) * ((α : ℂˣ) : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1
        rw [this, one_smul]
      unfold blockDiagMat
      rw [h3]
      have h1 : (Matrix.of fun (_ _ : Fin 1) => (1 : ℂ)) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [h1, Matrix.fromBlocks_one, map_one]
    · apply Subtype.ext
      rw [hg]
      change Matrix.scalar (Fin 2) (star (((α : ℂˣ) : ℂ) ^ 3)) = 1
      rw [hα3, star_one]
      simp
    · apply Subtype.ext
      change !![(u : ℂ) ^ 3, 0; 0, star ((u : ℂ) ^ 3)] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [hu_coe, hα3, star_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The group embedding `StandardModel.GaugeGroupℤ₃ →* PatiSalam.GaugeGroupI` induced by
quotienting `inclSM` by its kernel `StandardModel.gaugeGroupℤ₃SubGroup`. -/
noncomputable def embedSMℤ₃ : StandardModel.GaugeGroupℤ₃ →* GaugeGroupI :=
  QuotientGroup.lift StandardModel.gaugeGroupℤ₃SubGroup inclSM (by rw [← inclSM_ker])

@[simp]
lemma embedSMℤ₃_mk (x : StandardModel.GaugeGroupI) :
    embedSMℤ₃ (StandardModel.GaugeGroupℤ₃.mk x) = inclSM x := rfl

/-- The induced homomorphism `embedSMℤ₃` is injective. -/
lemma embedSMℤ₃_injective : Function.Injective embedSMℤ₃ := by
  have hsurj : Function.Surjective StandardModel.GaugeGroupℤ₃.mk := QuotientGroup.mk_surjective
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := hsurj q
  rw [MonoidHom.mem_ker, embedSMℤ₃_mk] at hq
  have hx : x ∈ StandardModel.gaugeGroupℤ₃SubGroup := by
    rw [← inclSM_ker]
    exact hq
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)

/-!

## D. The central `ℤ₂` quotient and embedding of `StandardModel.GaugeGroupℤ₆`

-/

/-- The `SU(4)` scalar matrix `ε • I₄` associated to a second root of unity `ε`. -/
noncomputable def gaugeGroupℤ₂SU4OfRoot (ε : rootsOfUnity 2 ℂ) :
    specialUnitaryGroup (Fin 4) ℂ :=
  let z : ℂ := ((ε : ℂˣ) : ℂ)
  ⟨Matrix.scalar (Fin 4) z, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    have hz : ‖z‖ = 1 := by
      simpa [z] using Complex.norm_eq_one_of_mem_rootsOfUnity ε.prop
    have hz2 : z ^ 2 = 1 := by
      simpa [z] using (mem_rootsOfUnity' 2 (ε : ℂˣ)).mp ε.prop
    have hstar : star z * z = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hz]; norm_num
    constructor
    · rw [Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
      funext i; simpa [Pi.star_def] using hstar
    · rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_four]
      calc
        z * z * z * z = (z ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hz2, one_pow]⟩

/-- The `SU(2)` scalar matrix `ε • I₂` associated to a second root of unity `ε`. -/
noncomputable def gaugeGroupℤ₂SU2OfRoot (ε : rootsOfUnity 2 ℂ) :
    specialUnitaryGroup (Fin 2) ℂ :=
  let z : ℂ := ((ε : ℂˣ) : ℂ)
  ⟨Matrix.scalar (Fin 2) z, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
    have hz : ‖z‖ = 1 := by
      simpa [z] using Complex.norm_eq_one_of_mem_rootsOfUnity ε.prop
    have hz2 : z ^ 2 = 1 := by
      simpa [z] using (mem_rootsOfUnity' 2 (ε : ℂˣ)).mp ε.prop
    have hstar : star z * z = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hz]; norm_num
    constructor
    · rw [Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
      funext i; simpa [Pi.star_def] using hstar
    · rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
      simpa [pow_two] using hz2⟩

/-- The element `(ε • I₄, ε • I₂, ε • I₂)` of `PatiSalam.GaugeGroupI` for `ε ∈ μ₂(ℂ)`. -/
noncomputable def gaugeGroupℤ₂OfRoot (ε : rootsOfUnity 2 ℂ) : GaugeGroupI :=
  (gaugeGroupℤ₂SU4OfRoot ε, gaugeGroupℤ₂SU2OfRoot ε, gaugeGroupℤ₂SU2OfRoot ε)

/-- The homomorphism `rootsOfUnity 2 ℂ →* PatiSalam.GaugeGroupI`. -/
noncomputable def gaugeGroupℤ₂Hom : rootsOfUnity 2 ℂ →* GaugeGroupI where
  toFun := gaugeGroupℤ₂OfRoot
  map_one' := by
    apply GaugeGroupI.ext <;> apply Subtype.ext <;>
      simp [GaugeGroupI.toSU4, GaugeGroupI.toSU2L, GaugeGroupI.toSU2R,
        gaugeGroupℤ₂OfRoot, gaugeGroupℤ₂SU4OfRoot, gaugeGroupℤ₂SU2OfRoot]
  map_mul' ε₁ ε₂ := by
    apply GaugeGroupI.ext <;> apply Subtype.ext <;>
      ext i j <;>
      simp [GaugeGroupI.toSU4, GaugeGroupI.toSU2L, GaugeGroupI.toSU2R,
        gaugeGroupℤ₂OfRoot, gaugeGroupℤ₂SU4OfRoot, gaugeGroupℤ₂SU2OfRoot, Matrix.scalar_apply]

/-- The central `ℤ₂` subgroup `{(1, 1, 1), (-1, -1, -1)}` of `PatiSalam.GaugeGroupI`. -/
noncomputable def gaugeGroupℤ₂SubGroup : Subgroup GaugeGroupI :=
  gaugeGroupℤ₂Hom.range

lemma gaugeGroupℤ₂OfRoot_mem_center (ε : rootsOfUnity 2 ℂ) :
    gaugeGroupℤ₂OfRoot ε ∈ Subgroup.center GaugeGroupI := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine GaugeGroupI.ext ?_ ?_ ?_ <;> apply Subtype.ext <;> ext i j <;>
    simp [map_mul, GaugeGroupI.toSU4, GaugeGroupI.toSU2L, GaugeGroupI.toSU2R,
      gaugeGroupℤ₂OfRoot, gaugeGroupℤ₂SU4OfRoot, gaugeGroupℤ₂SU2OfRoot,
      Matrix.scalar_apply, mul_comm]

lemma gaugeGroupℤ₂SubGroup_le_center :
    gaugeGroupℤ₂SubGroup ≤ Subgroup.center GaugeGroupI := by
  rintro g ⟨ε, rfl⟩
  exact gaugeGroupℤ₂OfRoot_mem_center ε

instance gaugeGroupℤ₂SubGroup_normal : gaugeGroupℤ₂SubGroup.Normal where
  conj_mem n hn g := by
    rwa [Subgroup.mem_center_iff.mp (gaugeGroupℤ₂SubGroup_le_center hn) g, mul_inv_cancel_right]

/-- The Pati-Salam gauge group quotiented by its central `ℤ₂` subgroup. -/
def GaugeGroupℤ₂ : Type :=
  GaugeGroupI ⧸ gaugeGroupℤ₂SubGroup

noncomputable instance : Group GaugeGroupℤ₂ :=
  inferInstanceAs (Group (GaugeGroupI ⧸ gaugeGroupℤ₂SubGroup))

namespace GaugeGroupℤ₂

/-- The quotient map `GaugeGroupI →* GaugeGroupℤ₂`. -/
noncomputable def mk : GaugeGroupI →* GaugeGroupℤ₂ :=
  QuotientGroup.mk' gaugeGroupℤ₂SubGroup

lemma mk_eq_one_iff (g : GaugeGroupI) : mk g = 1 ↔ g ∈ gaugeGroupℤ₂SubGroup :=
  QuotientGroup.eq_one_iff g

end GaugeGroupℤ₂

/-- For any second root of unity `ε`, `star (ε : ℂ) = ε`. -/
lemma star_rootOfUnity_two (ε : rootsOfUnity 2 ℂ) :
    star ((ε : ℂˣ) : ℂ) = ((ε : ℂˣ) : ℂ) := by
  have hz : ‖((ε : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity ε.prop
  have hz2 : ((ε : ℂˣ) : ℂ) ^ 2 = 1 := by
    simpa using (mem_rootsOfUnity' 2 (ε : ℂˣ)).mp ε.prop
  have hstar : star ((ε : ℂˣ) : ℂ) * ((ε : ℂˣ) : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hz]; norm_num
  have hne : ((ε : ℂˣ) : ℂ) ≠ 0 := (ε : ℂˣ).ne_zero
  apply mul_right_cancel₀ hne
  rw [hstar, ← pow_two, hz2]

/-- The exact preimage of `PatiSalam.gaugeGroupℤ₂SubGroup` under `inclSM` is
`StandardModel.gaugeGroupℤ₆SubGroup`. -/
lemma comap_gaugeGroupℤ₂SubGroup_inclSM :
    gaugeGroupℤ₂SubGroup.comap inclSM = StandardModel.gaugeGroupℤ₆SubGroup := by
  ext ⟨h, g, u⟩
  rw [Subgroup.mem_comap, StandardModel.mem_gaugeGroupℤ₆SubGroup_iff]
  constructor
  · rintro ⟨ε, hε⟩
    have h4 : blockDiagMat h.1 (u : ℂ) (star ((u : ℂ) ^ 3)) =
        Matrix.scalar (Fin 4) ((ε : ℂˣ) : ℂ) :=
      (congrArg (fun x => (GaugeGroupI.toSU4 x).1) hε).symm
    have h2L : g = gaugeGroupℤ₂SU2OfRoot ε := (congrArg GaugeGroupI.toSU2L hε).symm
    have h2R : StandardModel.GaugeGroupI.diagSU2 (u ^ 3) = gaugeGroupℤ₂SU2OfRoot ε :=
      (congrArg GaugeGroupI.toSU2R hε).symm
    have hu3 : (u : ℂ) ^ 3 = ((ε : ℂˣ) : ℂ) := by
      have h00 := congrArg
        (fun M : specialUnitaryGroup (Fin 2) ℂ => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h2R
      rw [StandardModel.GaugeGroupI.diagSU2_coe] at h00
      simpa [gaugeGroupℤ₂SU2OfRoot, Matrix.scalar_apply] using h00
    have hε2 : ((ε : ℂˣ) : ℂ) ^ 2 = 1 := by
      simpa using (mem_rootsOfUnity' 2 (ε : ℂˣ)).mp ε.prop
    have hu6 : (u : ℂ) ^ 6 = 1 := by
      calc
        (u : ℂ) ^ 6 = ((u : ℂ) ^ 3) ^ 2 := by ring
        _ = ((ε : ℂˣ) : ℂ) ^ 2 := by rw [hu3]
        _ = 1 := hε2
    let α : rootsOfUnity 6 ℂ := rootOfUnitaryPowEqOne u hu6
    have hh_eq : (u : ℂ) • h.1 = Matrix.scalar (Fin 3) ((ε : ℂˣ) : ℂ) :=
      (eq_of_blockDiagMat_eq_scalar h4).1
    refine ⟨α, ?_⟩
    apply StandardModel.GaugeGroupI.ext
    · apply Subtype.ext
      change Matrix.scalar (Fin 3) (((α : ℂˣ) : ℂ) ^ 2) = h.1
      have hα : ((α : ℂˣ) : ℂ) = (u : ℂ) := rfl
      rw [hα]
      have hstar_u : star (u : ℂ) * (u : ℂ) = 1 := u.2.1
      calc
        Matrix.scalar (Fin 3) ((u : ℂ) ^ 2)
            = star (u : ℂ) • Matrix.scalar (Fin 3) ((u : ℂ) ^ 3) := by
              ext i j
              simp only [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
              split_ifs
              · calc
                  (u : ℂ) ^ 2 = (star (u : ℂ) * (u : ℂ)) * (u : ℂ) ^ 2 := by rw [hstar_u, one_mul]
                  _ = star (u : ℂ) * (u : ℂ) ^ 3 := by ring
              · simp
        _ = star (u : ℂ) • ((u : ℂ) • h.1) := by rw [hu3, ← hh_eq]
        _ = h.1 := by rw [smul_smul, hstar_u, one_smul]
    · apply Subtype.ext
      rw [h2L]
      change Matrix.scalar (Fin 2) (star ((u : ℂ) ^ 3)) = Matrix.scalar (Fin 2) ((ε : ℂˣ) : ℂ)
      rw [hu3, star_rootOfUnity_two ε]
    · apply Subtype.ext
      rfl
  · rintro ⟨α, hα⟩
    have hα6 : ((α : ℂˣ) : ℂ) ^ 6 = 1 := by
      simpa using (mem_rootsOfUnity' 6 (α : ℂˣ)).mp α.prop
    let ε : rootsOfUnity 2 ℂ :=
      ⟨(α : ℂˣ) ^ 3, by
        rw [mem_rootsOfUnity']
        calc
          (((α : ℂˣ) ^ 3 : ℂˣ) : ℂ) ^ 2 = ((α : ℂˣ) : ℂ) ^ 6 := by push_cast; ring
          _ = 1 := hα6⟩
    have hε_coe : ((ε : ℂˣ) : ℂ) = ((α : ℂˣ) : ℂ) ^ 3 := by simp [ε]
    have hstar_ε : star (((α : ℂˣ) : ℂ) ^ 3) = ((α : ℂˣ) : ℂ) ^ 3 := by
      rw [← hε_coe, star_rootOfUnity_two ε]
    have hh : h = StandardModel.gaugeGroupℤ₆SU3OfRoot α :=
      (congrArg StandardModel.GaugeGroupI.toSU3 hα).symm
    have hg : g = StandardModel.gaugeGroupℤ₆SU2OfRoot α :=
      (congrArg StandardModel.GaugeGroupI.toSU2 hα).symm
    have hu : u = StandardModel.gaugeGroupℤ₆UnitaryOfRoot α :=
      (congrArg StandardModel.GaugeGroupI.toU1 hα).symm
    have hu_coe : (u : ℂ) = ((α : ℂˣ) : ℂ) := by rw [hu]; rfl
    refine ⟨ε, ?_⟩
    apply GaugeGroupI.ext
    · apply Subtype.ext
      change Matrix.scalar (Fin 4) ((ε : ℂˣ) : ℂ) = blockDiagMat h.1 (u : ℂ) (star ((u : ℂ) ^ 3))
      rw [hh, hu_coe, hstar_ε, ← hε_coe]
      have h3 : ((α : ℂˣ) : ℂ) • (StandardModel.gaugeGroupℤ₆SU3OfRoot α).1 =
          Matrix.scalar (Fin 3) ((ε : ℂˣ) : ℂ) := by
        rw [StandardModel.gaugeGroupℤ₆SU3OfRoot_eq_mul_id, smul_smul, hε_coe]
        ext i j
        simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> ring
      unfold blockDiagMat
      rw [h3]
      symm
      change Matrix.reindex finSumFinEquiv finSumFinEquiv _ = _
      rw [Matrix.reindex_apply]
      ext i j
      obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
      cases i' with
      | inl i3 =>
        cases j' with
        | inl j3 =>
          simp [Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            finSumFinEquiv.injective.eq_iff]
        | inr j1 =>
          simp [Matrix.submatrix_apply, Matrix.scalar_apply, finSumFinEquiv.injective.eq_iff]
      | inr i1 =>
        cases j' with
        | inl j3 =>
          simp [Matrix.submatrix_apply, Matrix.scalar_apply, finSumFinEquiv.injective.eq_iff]
        | inr j1 =>
          fin_cases i1; fin_cases j1
          simp [Matrix.submatrix_apply, Matrix.scalar_apply]
    · apply Subtype.ext
      rw [hg]
      change Matrix.scalar (Fin 2) ((ε : ℂˣ) : ℂ) = Matrix.scalar (Fin 2) (star (((α : ℂˣ) : ℂ) ^ 3))
      rw [hstar_ε, hε_coe]
    · apply Subtype.ext
      change Matrix.scalar (Fin 2) ((ε : ℂˣ) : ℂ) = !![(u : ℂ) ^ 3, 0; 0, star ((u : ℂ) ^ 3)]
      rw [hu_coe, hstar_ε, hε_coe]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- The image of `StandardModel.gaugeGroupℤ₆SubGroup` under `inclSM` lies inside
`PatiSalam.gaugeGroupℤ₂SubGroup`. -/
lemma sm_ℤ₆_factor_through_gaugeGroupℤ₂SubGroup :
    StandardModel.gaugeGroupℤ₆SubGroup.map inclSM ≤ gaugeGroupℤ₂SubGroup := by
  rw [Subgroup.map_le_iff_le_comap, comap_gaugeGroupℤ₂SubGroup_inclSM]

/-- The group homomorphism `StandardModel.GaugeGroupℤ₆ →* PatiSalam.GaugeGroupℤ₂` induced by
`inclSM`. -/
noncomputable def embedSMℤ₆Toℤ₂ : StandardModel.GaugeGroupℤ₆ →* GaugeGroupℤ₂ :=
  QuotientGroup.lift StandardModel.gaugeGroupℤ₆SubGroup
    (GaugeGroupℤ₂.mk.comp inclSM)
    (fun x hx => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, GaugeGroupℤ₂.mk_eq_one_iff]
      exact sm_ℤ₆_factor_through_gaugeGroupℤ₂SubGroup ⟨x, hx, rfl⟩)

@[simp]
lemma embedSMℤ₆Toℤ₂_mk (x : StandardModel.GaugeGroupI) :
    embedSMℤ₆Toℤ₂ (StandardModel.GaugeGroupℤ₆.mk x) = GaugeGroupℤ₂.mk (inclSM x) := rfl

/-- The induced homomorphism `embedSMℤ₆Toℤ₂ : StandardModel.GaugeGroupℤ₆ →* PatiSalam.GaugeGroupℤ₂`
is injective. -/
lemma embedSMℤ₆Toℤ₂_injective : Function.Injective embedSMℤ₆Toℤ₂ := by
  have hsurj : Function.Surjective StandardModel.GaugeGroupℤ₆.mk := QuotientGroup.mk_surjective
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := hsurj q
  rw [MonoidHom.mem_ker, embedSMℤ₆Toℤ₂_mk, GaugeGroupℤ₂.mk_eq_one_iff] at hq
  have hx6 : x ∈ StandardModel.gaugeGroupℤ₆SubGroup := by
    rw [← comap_gaugeGroupℤ₂SubGroup_inclSM]
    exact hq
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx6)

end PatiSalam
