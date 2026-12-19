/-
Copyright (c) 2026 DAS Autonomous Cognitive-Core. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Contour Formalization for `L-quantum-problems-six-dimensional-mub-three`

Constructive Lean 4.36.0 proof of the lower bound `has 3` (three pairwise mutually unbiased
orthonormal bases in `ℂ^6` via `U(2) ⊗ U(3)` Kronecker products) together with an exact
complex-Hadamard gauge reduction of the upper bound (`∀ m, has m → m ≤ 3`, i.e. `¬ has 4`).

## Contents
1. Three pairwise MUBs in `U(2)` (`u0, u1, u2`).
2. Three pairwise MUBs in `U(3)` (`v0, v1, v2`) via cube root of unity `ω = (-1 + I√3)/2`.
3. General `U(2) ⊗ U(3) → U(6)` Kronecker product `kron23` preserving unitarity and
   multiplying cross-basis squared overlaps.
4. Exact proof of `mub6_has_three` matching the frozen `L-quantum-problems-six-dimensional-mub-three`
   `has 3` target.
5. Exact complex-Hadamard gauge reduction `mub6_four_iff_hadamard_triple` reducing the upper
   bound `has 4 → False` to the non-existence of three mutually unbiased order-6 complex Hadamard
   matrices `H₁, H₂, H₃`.
-/

namespace SixDimensionalMubThreeContour

open Matrix

noncomputable section

/-- Exact frozen MUB predicate in dimension `6`: `HasMUB6 n` holds iff there exist `n` unitary
`6 × 6` matrices whose pairwise cross-overlaps all have squared modulus `1 / 6`. -/
def HasMUB6 (n : ℕ) : Prop :=
  ∃ B : Fin n → ↥(Matrix.unitaryGroup (Fin 6) ℂ), ∀ i j : Fin n, i ≠ j →
    ∀ a b : Fin 6, ‖(star ((B i).val) * (B j).val) a b‖ ^ (2 : ℕ) = (6 : ℝ)⁻¹

/-- Order-6 complex Hadamard predicate: `H^* H = 6 I` and every entry has modulus `1`. -/
def IsComplexHadamard6 (H : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  star H * H = (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
  ∀ a b : Fin 6, ‖H a b‖ ^ (2 : ℕ) = 1

/-! ## 1. Three MUBs in dimension 2 -/

private noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private lemma invSqrt2_pow_two : invSqrt2 ^ (2 : ℕ) = ((2 : ℝ)⁻¹ : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, h2]
  rw [sq, invSqrt2, ← Complex.ofReal_mul, hinv]
  norm_num

@[simp]
private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

@[simp]
private lemma conj_invSqrt2 : starRingEnd ℂ invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

private lemma normSq_invSqrt2 : Complex.normSq invSqrt2 = (2 : ℝ)⁻¹ := by
  simp only [invSqrt2, Complex.normSq_ofReal]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2]

private noncomputable def u0 : Matrix (Fin 2) (Fin 2) ℂ := 1

private noncomputable def u1 : Matrix (Fin 2) (Fin 2) ℂ :=
  invSqrt2 • !![1, 1; 1, -1]

private noncomputable def u2 : Matrix (Fin 2) (Fin 2) ℂ :=
  invSqrt2 • !![1, 1; Complex.I, -Complex.I]

private noncomputable def uFamily : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => u0
  | 1 => u1
  | 2 => u2

private lemma uFamily_unitary (k : Fin 3) : uFamily k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  fin_cases k
  · simp [uFamily, u0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [uFamily, u1, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Complex.star_def, map_mul,
        conj_invSqrt2, Matrix.one_apply]
       ring_nf
       rw [invSqrt2_pow_two]
       norm_num)
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [uFamily, u2, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [invSqrt2_pow_two]
      norm_num
    · simp [uFamily, u2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [uFamily, u2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [uFamily, u2, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      rw [invSqrt2_pow_two, Complex.I_sq]
      norm_num

private lemma uFamily_mub (i j : Fin 3) (hij : i ≠ j) (a b : Fin 2) :
    ‖(star (uFamily i) * uFamily j) a b‖ ^ (2 : ℕ) = (2 : ℝ)⁻¹ := by
  rw [Complex.sq_norm]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · fin_cases a <;> fin_cases b <;>
      simp [uFamily, u0, u1, normSq_invSqrt2]
  · fin_cases a <;> fin_cases b <;>
      simp [uFamily, u0, u2, Complex.normSq_mul, normSq_invSqrt2]
  · fin_cases a <;> fin_cases b <;>
      simp [uFamily, u0, u1, normSq_invSqrt2]
  · exact absurd rfl hij
  · fin_cases a <;> fin_cases b <;>
      (simp only [uFamily, u1, u2, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, conj_invSqrt2]
       ring_nf
       rw [invSqrt2_pow_two]
       simp [Complex.normSq_apply]
       norm_num)
  · fin_cases a <;> fin_cases b <;>
      simp [uFamily, u0, u2, Complex.normSq_mul, normSq_invSqrt2]
  · fin_cases a <;> fin_cases b <;>
      (simp only [uFamily, u1, u2, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, conj_invSqrt2]
       ring_nf
       rw [invSqrt2_pow_two]
       simp [Complex.normSq_apply]
       norm_num)
  · exact absurd rfl hij

/-! ## 2. Three MUBs in dimension 3 -/

private noncomputable def invSqrt3 : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)

private lemma invSqrt3_pow_two : invSqrt3 ^ (2 : ℕ) = ((3 : ℝ)⁻¹ : ℂ) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, h3]
  rw [sq, invSqrt3, ← Complex.ofReal_mul, hinv]
  norm_num

@[simp]
private lemma conj_invSqrt3 : starRingEnd ℂ invSqrt3 = invSqrt3 := by
  simp [invSqrt3]

private lemma normSq_invSqrt3 : Complex.normSq invSqrt3 = (3 : ℝ)⁻¹ := by
  simp only [invSqrt3, Complex.normSq_ofReal]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h3]

private noncomputable def omega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omega_sq : omega * omega = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega, Complex.mul_re]
    nlinarith
  · simp only [omega, Complex.mul_im]
    ring

private lemma omega_pow_two : omega ^ (2 : ℕ) = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  rw [sq, omega_sq]

private lemma omega_pow_three : omega ^ (3 : ℕ) = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_pow_two]
  apply Complex.ext <;> simp [omega] <;> nlinarith

private lemma omega_pow_four : omega ^ (4 : ℕ) = omega := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, omega_pow_three, one_mul]

@[simp]
private lemma conj_omega : starRingEnd ℂ omega = omega * omega := by
  rw [omega_sq]
  apply Complex.ext <;> simp [omega]

private lemma normSq_omega : Complex.normSq omega = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [omega, Complex.normSq_apply]
  nlinarith

private noncomputable def v0 : Matrix (Fin 3) (Fin 3) ℂ := 1

private noncomputable def v1 : Matrix (Fin 3) (Fin 3) ℂ :=
  invSqrt3 • !![1, 1, 1; 1, omega, omega * omega; 1, omega * omega, omega]

private noncomputable def v2 : Matrix (Fin 3) (Fin 3) ℂ :=
  invSqrt3 • !![1, 1, 1; omega, omega * omega, 1; omega, 1, omega * omega]

private noncomputable def vFamily : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => v0
  | 1 => v1
  | 2 => v2

private lemma vFamily_unitary (k : Fin 3) : vFamily k ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases k
  · simp [vFamily, v0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [vFamily, v1, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Complex.star_def, map_mul,
        conj_invSqrt3, Matrix.one_apply]
       ring_nf
       simp only [invSqrt3_pow_two, omega_pow_two]
       apply Complex.ext <;> simp [omega] <;> nlinarith)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [vFamily, v2, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Complex.star_def, map_mul,
        conj_invSqrt3, Matrix.one_apply]
       ring_nf
       simp only [invSqrt3_pow_two, omega_pow_two]
       apply Complex.ext <;> simp [omega] <;> nlinarith)

private lemma vFamily_mub (i j : Fin 3) (hij : i ≠ j) (a b : Fin 3) :
    ‖(star (vFamily i) * vFamily j) a b‖ ^ (2 : ℕ) = (3 : ℝ)⁻¹ := by
  rw [Complex.sq_norm]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · fin_cases a <;> fin_cases b <;>
      simp [vFamily, v0, v1, Complex.normSq_mul, normSq_invSqrt3, normSq_omega]
  · fin_cases a <;> fin_cases b <;>
      simp [vFamily, v0, v2, Complex.normSq_mul, normSq_invSqrt3, normSq_omega]
  · fin_cases a <;> fin_cases b <;>
      simp [vFamily, v0, v1, Complex.normSq_mul, normSq_invSqrt3, normSq_omega]
  · exact absurd rfl hij
  · fin_cases a <;> fin_cases b <;>
      (simp only [vFamily, v1, v2, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, conj_invSqrt3]
       ring_nf
       simp only [invSqrt3_pow_two, omega_pow_two]
       simp [omega, Complex.normSq_apply]
       nlinarith)
  · fin_cases a <;> fin_cases b <;>
      simp [vFamily, v0, v2, Complex.normSq_mul, normSq_invSqrt3, normSq_omega]
  · fin_cases a <;> fin_cases b <;>
      (simp only [vFamily, v1, v2, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, conj_invSqrt3]
       ring_nf
       simp only [invSqrt3_pow_two, omega_pow_two]
       simp [omega, Complex.normSq_apply]
       nlinarith)
  · exact absurd rfl hij

/-! ## 3. Kronecker product `U(2) ⊗ U(3) → U(6)` and `HasMUB6 3` -/

/-- Row/column index decomposition `Fin 6 → Fin 2` (quotient by 3). -/
def q2 (x : Fin 6) : Fin 2 := ⟨x.val / 3, by omega⟩

/-- Row/column index decomposition `Fin 6 → Fin 3` (remainder mod 3). -/
def r3 (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Kronecker product `U ⊗ V` in `Matrix (Fin 6) (Fin 6) ℂ`. -/
def kron23 (U : Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun x y => U (q2 x) (q2 y) * V (r3 x) (r3 y)

private lemma star_kron23 (U : Matrix (Fin 2) (Fin 2) ℂ) (V : Matrix (Fin 3) (Fin 3) ℂ) :
    star (kron23 U V) = kron23 (star U) (star V) := by
  ext x y
  simp [kron23, star_mul']

private lemma kron23_mul (U1 U2 : Matrix (Fin 2) (Fin 2) ℂ)
    (V1 V2 : Matrix (Fin 3) (Fin 3) ℂ) :
    kron23 U1 V1 * kron23 U2 V2 = kron23 (U1 * U2) (V1 * V2) := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    (simp [kron23, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_three,
      q2, r3]
     ring)

private lemma kron23_one :
    kron23 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [kron23, q2, r3, Matrix.one_apply]

/-- Unitarity of the Kronecker product `kron23 U V`. -/
lemma kron23_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    kron23 U V ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  rw [star_kron23, kron23_mul, hU, hV, kron23_one]

/-- Constructive lower bound of `L-quantum-problems-six-dimensional-mub-three`:
there exist `3` pairwise mutually unbiased orthonormal bases in `ℂ^6`. -/
theorem mub6_has_three : HasMUB6 3 := by
  refine ⟨fun k => ⟨kron23 (uFamily k) (vFamily k),
    kron23_mem_unitaryGroup (uFamily_unitary k) (vFamily_unitary k)⟩, ?_⟩
  intro i j hij a b
  rw [star_kron23, kron23_mul]
  change ‖(star (uFamily i) * uFamily j) (q2 a) (q2 b) *
      (star (vFamily i) * vFamily j) (r3 a) (r3 b)‖ ^ (2 : ℕ) = (6 : ℝ)⁻¹
  rw [Complex.sq_norm, Complex.normSq_mul]
  have hu : Complex.normSq ((star (uFamily i) * uFamily j) (q2 a) (q2 b)) = (2 : ℝ)⁻¹ := by
    simpa [Complex.sq_norm] using uFamily_mub i j hij (q2 a) (q2 b)
  have hv : Complex.normSq ((star (vFamily i) * vFamily j) (r3 a) (r3 b)) = (3 : ℝ)⁻¹ := by
    simpa [Complex.sq_norm] using vFamily_mub i j hij (r3 a) (r3 b)
  rw [hu, hv]
  norm_num

/-! ## 4. Exact Complex-Hadamard Contour Reduction of the Upper Bound (`∀ m, HasMUB6 m → m ≤ 3`) -/

private lemma unitary_star_mul_self {U : Matrix (Fin 6) (Fin 6) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) : star U * U = 1 := by
  simpa [mul_eq_one_comm] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma sq_norm_smul_real (r : ℝ) (z : ℂ) :
    ‖((r : ℂ) * z)‖ ^ (2 : ℕ) = r ^ 2 * ‖z‖ ^ (2 : ℕ) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_ofReal, sq]

private noncomputable def sqrt6C : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)
private noncomputable def invSqrt6C : ℂ := (((Real.sqrt 6)⁻¹ : ℝ) : ℂ)

private lemma sqrt6C_mul_self : sqrt6C * sqrt6C = 6 := by
  have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  rw [sqrt6C, ← Complex.ofReal_mul, hsq]
  norm_num

private lemma invSqrt6C_mul_self : invSqrt6C * invSqrt6C = ((6 : ℝ)⁻¹ : ℂ) := by
  have hsq : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (6 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [invSqrt6C, ← Complex.ofReal_mul, hsq]
  norm_num

private lemma invSqrt6C_mul_sqrt6C : invSqrt6C * sqrt6C = 1 := by
  have hpos : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [invSqrt6C, sqrt6C, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos]
  norm_num

@[simp]
private lemma star_sqrt6C : star sqrt6C = sqrt6C := by
  simp [sqrt6C]

@[simp]
private lemma star_invSqrt6C : star invSqrt6C = invSqrt6C := by
  simp [invSqrt6C]

/-- Left-multiplying an MUB family by `(B 0)⁻¹` sets the zeroth basis to `1` while
preserving all pairwise cross-overlaps. -/
lemma mub_left_unitary_gauge {m : ℕ} (hm : 0 < m)
    (B : Fin m → ↥(Matrix.unitaryGroup (Fin 6) ℂ))
    (hMub : ∀ i j : Fin m, i ≠ j →
      ∀ a b : Fin 6, ‖(star ((B i).val) * (B j).val) a b‖ ^ (2 : ℕ) = (6 : ℝ)⁻¹) :
    ∃ B' : Fin m → ↥(Matrix.unitaryGroup (Fin 6) ℂ),
      (B' ⟨0, hm⟩).val = 1 ∧
      ∀ i j : Fin m, i ≠ j →
        ∀ a b : Fin 6, ‖(star ((B' i).val) * (B' j).val) a b‖ ^ (2 : ℕ) = (6 : ℝ)⁻¹ := by
  let U0inv : ↥(Matrix.unitaryGroup (Fin 6) ℂ) := (B ⟨0, hm⟩)⁻¹
  refine ⟨fun i => U0inv * B i, ?_, ?_⟩
  · exact congrArg Subtype.val (inv_mul_cancel (B ⟨0, hm⟩))
  · intro i j hij a b
    have hU0' : star (U0inv.val) * U0inv.val = 1 := unitary_star_mul_self U0inv.2
    have hstar : star ((U0inv * B i).val) * (U0inv * B j).val =
        star ((B i).val) * (B j).val := by
      change star (U0inv.val * (B i).val) * (U0inv.val * (B j).val) =
        star ((B i).val) * (B j).val
      rw [star_mul, ← mul_assoc, mul_assoc (star (B i).val), hU0', mul_one]
    rw [hstar]
    exact hMub i j hij a b

/-- Scaling a unitary matrix `U` unbiased to `1` by `√6` yields an order-6 complex Hadamard matrix. -/
lemma scaled_unitary_is_complexHadamard6 (U : Matrix (Fin 6) (Fin 6) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hUnbiased : ∀ a b : Fin 6, ‖U a b‖ ^ (2 : ℕ) = (6 : ℝ)⁻¹) :
    IsComplexHadamard6 (sqrt6C • U) := by
  refine ⟨?_, ?_⟩
  · have hU' : star U * U = 1 := unitary_star_mul_self hU
    rw [star_smul, star_sqrt6C, smul_mul_smul_comm, sqrt6C_mul_self, hU']
  · intro a b
    simp only [Matrix.smul_apply, smul_eq_mul, sqrt6C]
    rw [sq_norm_smul_real (Real.sqrt 6) (U a b), Real.sq_sqrt (by norm_num), hUnbiased a b]
    norm_num

/-- Exact contour reduction of the upper bound (`HasMUB6 4`): four MUBs in `ℂ^6` exist if and
only if there exist three order-6 complex Hadamard matrices `H₁, H₂, H₃` whose pairwise scaled
products `((√6)⁻¹) • (star Hᵢ * Hⱼ)` are also order-6 complex Hadamard matrices. -/
theorem mub6_four_iff_hadamard_triple :
    HasMUB6 4 ↔
      ∃ H : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ,
        (∀ i : Fin 3, IsComplexHadamard6 (H i)) ∧
        ∀ i j : Fin 3, i ≠ j →
          IsComplexHadamard6 (invSqrt6C • (star (H i) * H j)) := by
  constructor
  · rintro ⟨B, hMub⟩
    obtain ⟨B', hB0, hMub'⟩ := mub_left_unitary_gauge (by decide) B hMub
    refine ⟨fun i => sqrt6C • (B' i.succ).val, ?_, ?_⟩
    · intro i
      apply scaled_unitary_is_complexHadamard6 _ (B' i.succ).2
      intro a b
      have h0 : (⟨0, by decide⟩ : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have h := hMub' ⟨0, by decide⟩ i.succ h0 a b
      rw [hB0, star_one, one_mul] at h
      exact h
    · intro i j hij
      have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      have hprod :
          invSqrt6C • (star (sqrt6C • (B' i.succ).val) * (sqrt6C • (B' j.succ).val)) =
            sqrt6C • (star (B' i.succ).val * (B' j.succ).val) := by
        rw [star_smul, star_sqrt6C, smul_mul_smul_comm, smul_smul, ← mul_assoc,
          invSqrt6C_mul_sqrt6C, one_mul]
      rw [hprod]
      apply scaled_unitary_is_complexHadamard6
      · rw [Matrix.mem_unitaryGroup_iff]
        have hj : (B' j.succ).val * star (B' j.succ).val = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (B' j.succ).2
        have hi' : star (B' i.succ).val * (B' i.succ).val = 1 :=
          unitary_star_mul_self (B' i.succ).2
        rw [star_mul, ← mul_assoc, mul_assoc (star (B' i.succ).val), hj, mul_one, star_star, hi']
      · exact hMub' i.succ j.succ hij'
  · rintro ⟨H, hHad, hPair⟩
    have hUnit : ∀ i : Fin 3, invSqrt6C • H i ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
      intro i
      rw [Matrix.mem_unitaryGroup_iff]
      have hstar : star (invSqrt6C • H i) * (invSqrt6C • H i) = 1 := by
        rw [star_smul, star_invSqrt6C, smul_mul_smul_comm, invSqrt6C_mul_self, (hHad i).1,
          smul_smul]
        norm_num
      exact mul_eq_one_comm.mp hstar
    let B : Fin 4 → ↥(Matrix.unitaryGroup (Fin 6) ℂ) := fun idx =>
      Fin.cases ⟨1, one_mem _⟩ (fun i => ⟨invSqrt6C • H i, hUnit i⟩) idx
    refine ⟨B, ?_⟩
    intro x y hxy a b
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => exact absurd rfl hxy
      | succ j =>
        simp only [B, Fin.cases_zero, Fin.cases_succ, star_one, one_mul, Matrix.smul_apply,
          smul_eq_mul, invSqrt6C]
        rw [sq_norm_smul_real (Real.sqrt 6)⁻¹ (H j a b), inv_pow, Real.sq_sqrt (by norm_num),
          (hHad j).2 a b, mul_one]
    | succ i =>
      cases y using Fin.cases with
      | zero =>
        simp only [B, Fin.cases_zero, Fin.cases_succ, mul_one, star_smul, star_invSqrt6C,
          Matrix.smul_apply, smul_eq_mul]
        change ‖(((Real.sqrt 6)⁻¹ : ℝ) : ℂ) * star (H i) a b‖ ^ (2 : ℕ) = (6 : ℝ)⁻¹
        rw [sq_norm_smul_real (Real.sqrt 6)⁻¹ (star (H i) a b), inv_pow,
          Real.sq_sqrt (by norm_num)]
        have hnorm : ‖star (H i) a b‖ ^ (2 : ℕ) = 1 := by
          simpa [Matrix.star_apply, Complex.sq_norm, Complex.normSq_conj] using (hHad i).2 b a
        rw [hnorm, mul_one]
      | succ j =>
        have hij : i ≠ j := fun h => hxy (congrArg Fin.succ h)
        have hEnt := (hPair i j hij).2 a b
        have hstar_prod :
            star (invSqrt6C • H i) * (invSqrt6C • H j) =
              invSqrt6C • (invSqrt6C • (star (H i) * H j)) := by
          rw [star_smul, star_invSqrt6C, smul_mul_smul_comm, ← smul_smul]
        simp only [B, Fin.cases_succ]
        rw [hstar_prod]
        simp only [Matrix.smul_apply, smul_eq_mul, invSqrt6C]
        rw [sq_norm_smul_real (Real.sqrt 6)⁻¹, sq_norm_smul_real (Real.sqrt 6)⁻¹,
          inv_pow, Real.sq_sqrt (by norm_num)]
        rw [Matrix.smul_apply, smul_eq_mul, invSqrt6C,
          sq_norm_smul_real (Real.sqrt 6)⁻¹ ((star (H i) * H j) a b), inv_pow,
          Real.sq_sqrt (by norm_num)] at hEnt
        linarith

end

end SixDimensionalMubThreeContour
