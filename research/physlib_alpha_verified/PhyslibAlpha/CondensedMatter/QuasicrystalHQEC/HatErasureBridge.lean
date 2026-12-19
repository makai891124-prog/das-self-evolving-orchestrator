/-
Copyright (c) 2026 Phase 9 Theoretical Physics Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xinghan Formalization Architect
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PhyslibAlpha.LatticeQFT.OpenSquareLattice.Basic
/-!

# Aperiodic quasicrystal 4D-to-2D holographic erasure recovery and Z₂ chirality flux

Exact `ℤ[φ]` cut-and-project holographic bijection, `SL(2, ℤ)` hyperbolic inflation duality,
Smith–Myers–Kaplan–Goodman-Strauss `M_HTPF` chirality reflection ratio, `H¹(·, ℤ₂)` holonomy
obstructions, `ℤ₂` plaquette gauge invariance on `OpenSquareLattice`, and Diophantine holographic
erasure recovery.

## i. Overview

The Hat aperiodic monotile admits a 4D-to-2D cut-and-project description from the periodic bulk
lattice `ℤ⁴` into `ℤ[φ] × ℤ[φ] ⊂ ℝ²` where `φ = (1 + √5)/2`. Because `√5` is irrational,
the physical boundary projection `projPhys : ℤ⁴ → ℤ[φ]²` embeds injectively into `ℝ²` and pairs
with the Galois-conjugate internal window projection `projInt : ℤ⁴ → ℤ[φ]²` (`φ ↦ 1 - φ`).
Under the unimodular hyperbolic matrix `M_hat = [[2, 1], [1, 1]] ∈ SL(2, ℤ)`, bulk inflation
scales the physical boundary by `φ² = 1 + φ` while contracting the internal window by `φ⁻² = 2 - φ`.

On the discrete gauge side, local tile-matching chirality flips define a `ℤ₂`-valued 1-cocycle
whose closed-loop holonomy obstructs global `±1` orientation lifts (`H¹(·, ℤ₂)` obstruction).
On `LatticeQFT.OpenSquareLattice`, `ℤ₂` link fields `α : L.Link → ZMod 2` obey exact plaquette
gauge invariance `d₁ (α + d₀ g) = d₁ α`. Finally, the Diophantine lower bound
`|x_∥| · |x_⊥| ≥ 1` on nonzero `ℤ[φ]` elements guarantees unique recovery of erased bulk nodes
from boundary syndrome or neighbor-edge data inside any bounded internal window.

## ii. Key results

- `CondensedMatter.QuasicrystalHQEC.ZPhi` : golden quadratic integer ring `ℤ[φ]` with Galois
  conjugation and multiplicative norm.
- `CondensedMatter.QuasicrystalHQEC.evalReal_injective` : injectivity of `ℤ[φ] → ℝ` via
  irrationality of `√5`.
- `CondensedMatter.QuasicrystalHQEC.holographicEquiv` : exact `Bulk4D ≃ ZPhi × ZPhi` bijection
  and real-plane injectivity `evalReal2D_projPhys_injective`.
- `CondensedMatter.QuasicrystalHQEC.bulkInflate4D_duality` : simultaneous boundary `φ²` inflation
  and internal `φ⁻²` contraction with unit reciprocal product.
- `CondensedMatter.QuasicrystalHQEC.hatHTPF_charPoly_and_perron` : exact characteristic
  polynomial `(λ² - 7λ + 1)(λ - 1)(λ + 1)` and `ℤ[φ]⁴` Perron eigenvector of `M_HTPF`.
- `CondensedMatter.QuasicrystalHQEC.chirality_holonomy_obstruction` : `H¹(·, ℤ₂)` obstruction
  forbidding global orientation lifts along non-trivial `ℤ₂` loops.
- `CondensedMatter.QuasicrystalHQEC.z2PlaquetteFlux_gauge_invariant` : exact `ℤ₂` plaquette flux
  gauge invariance on `LatticeQFT.OpenSquareLattice`.
- `CondensedMatter.QuasicrystalHQEC.hqec_erasure_unique_recovery` : Diophantine window-bounded
  unique recovery of erased 4D bulk states from 2D holographic boundary data.

## iii. Table of contents

- A. Golden quadratic integer ring `ℤ[φ]` and real embedding injectivity
- B. 4D bulk to 2D boundary holographic bijection and `SL(2, ℤ)` inflation duality
- C. Hat `M_HTPF` substitution spectrum and `φ⁴` chirality reflection ratio
- D. `ℤ₂` chirality holonomy obstruction and `OpenSquareLattice` plaquette gauge invariance
- E. Diophantine norm separation and holographic erasure recovery

## iv. References

* D. Smith, J. S. Myers, C. S. Kaplan, and C. Goodman-Strauss, *An aperiodic monotile*,
  Combinatorial Theory 4(1) (2024), #6.
* F. Pastawski, B. Yoshida, D. Harlow, and J. Preskill, *Holographic quantum error-correcting
  codes: toy models for the bulk/boundary correspondence*, JHEP 06 (2015), 149.
-/

@[expose] public section

namespace CondensedMatter

namespace QuasicrystalHQEC

open Matrix

/-!

## A. Golden quadratic integer ring `ℤ[φ]` and real embedding injectivity

-/

/-- Exact golden quadratic integer ring `ℤ[φ]` (`φ² = φ + 1`), representing `a + b φ`. -/
@[ext]
structure ZPhi where
  /-- Rational integer coefficient `a` in `a + b φ`. -/
  a : ℤ
  /-- Golden coefficient `b` in `a + b φ`. -/
  b : ℤ
  deriving DecidableEq, Repr

namespace ZPhi

/-- Zero element of `ℤ[φ]`. -/
def zero : ZPhi := ⟨0, 0⟩

/-- Multiplicative identity `1` of `ℤ[φ]`. -/
def one : ZPhi := ⟨1, 0⟩

/-- The golden generator `φ` satisfying `φ² = φ + 1`. -/
def phi : ZPhi := ⟨0, 1⟩

/-- Canonical embedding `ℤ → ℤ[φ]`. -/
def ofInt (n : ℤ) : ZPhi := ⟨n, 0⟩

/-- Addition on `ℤ[φ]`. -/
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩

/-- Additive negation on `ℤ[φ]`. -/
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩

/-- Subtraction on `ℤ[φ]`. -/
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication on `ℤ[φ]` induced by `φ² = φ + 1`. -/
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Natural-number power on `ℤ[φ]`. -/
def pow (x : ZPhi) : ℕ → ZPhi
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Galois conjugation `φ ↦ 1 - φ` sending `a + b φ` to `(a + b) - b φ`. -/
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩

/-- Algebraic field norm `N(a + b φ) = a² + a b - b²`. -/
def norm (x : ZPhi) : ℤ := x.a * x.a + x.a * x.b - x.b * x.b

instance : Zero ZPhi := ⟨zero⟩
instance : One ZPhi := ⟨one⟩
instance : Add ZPhi := ⟨add⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Mul ZPhi := ⟨mul⟩

/-- Commutative ring structure on `ℤ[φ]`. -/
instance : CommRing ZPhi where
  add := add
  add_assoc x y z := ZPhi.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero := zero
  zero_add x := ZPhi.ext (Int.zero_add _) (Int.zero_add _)
  add_zero x := ZPhi.ext (Int.add_zero _) (Int.add_zero _)
  nsmul := nsmulRec
  nsmul_zero x := rfl
  nsmul_succ n x := rfl
  neg := neg
  zsmul := zsmulRec
  zsmul_zero' x := rfl
  zsmul_succ' n x := rfl
  zsmul_neg' n x := rfl
  neg_add_cancel x := ZPhi.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm x y := ZPhi.ext (Int.add_comm _ _) (Int.add_comm _ _)
  sub := sub
  sub_eq_add_neg x y := ZPhi.ext Int.sub_eq_add_neg Int.sub_eq_add_neg
  mul := mul
  mul_assoc x y z := ZPhi.ext
    (by show (x.a * y.a + x.b * y.b) * z.a + (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.a + y.b * z.b) + x.b * (y.a * z.b + y.b * z.a + y.b * z.b); ring)
    (by show (x.a * y.a + x.b * y.b) * z.b + (x.a * y.b + x.b * y.a + x.b * y.b) * z.a +
          (x.a * y.b + x.b * y.a + x.b * y.b) * z.b =
          x.a * (y.a * z.b + y.b * z.a + y.b * z.b) + x.b * (y.a * z.a + y.b * z.b) +
          x.b * (y.a * z.b + y.b * z.a + y.b * z.b); ring)
  one := one
  one_mul x := ZPhi.ext (by show 1 * x.a + 0 * x.b = x.a; ring)
    (by show 1 * x.b + 0 * x.a + 0 * x.b = x.b; ring)
  mul_one x := ZPhi.ext (by show x.a * 1 + x.b * 0 = x.a; ring)
    (by show x.a * 0 + x.b * 1 + x.b * 0 = x.b; ring)
  zero_mul x := ZPhi.ext (by show 0 * x.a + 0 * x.b = 0; ring)
    (by show 0 * x.b + 0 * x.a + 0 * x.b = 0; ring)
  mul_zero x := ZPhi.ext (by show x.a * 0 + x.b * 0 = 0; ring)
    (by show x.a * 0 + x.b * 0 + x.b * 0 = 0; ring)
  npow n x := pow x n
  npow_zero x := rfl
  npow_succ n x := rfl
  left_distrib x y z := ZPhi.ext
    (by show x.a * (y.a + z.a) + x.b * (y.b + z.b) =
          (x.a * y.a + x.b * y.b) + (x.a * z.a + x.b * z.b); ring)
    (by show x.a * (y.b + z.b) + x.b * (y.a + z.a) + x.b * (y.b + z.b) =
          (x.a * y.b + x.b * y.a + x.b * y.b) + (x.a * z.b + x.b * z.a + x.b * z.b); ring)
  right_distrib x y z := ZPhi.ext
    (by show (x.a + y.a) * z.a + (x.b + y.b) * z.b =
          (x.a * z.a + x.b * z.b) + (y.a * z.a + y.b * z.b); ring)
    (by show (x.a + y.a) * z.b + (x.b + y.b) * z.a + (x.b + y.b) * z.b =
          (x.a * z.b + x.b * z.a + x.b * z.b) + (y.a * z.b + y.b * z.a + y.b * z.b); ring)
  mul_comm x y := ZPhi.ext
    (by show x.a * y.a + x.b * y.b = y.a * x.a + y.b * x.b; ring)
    (by show x.a * y.b + x.b * y.a + x.b * y.b = y.a * x.b + y.b * x.a + y.b * x.b; ring)

@[simp] lemma zero_a : (0 : ZPhi).a = 0 := rfl
@[simp] lemma zero_b : (0 : ZPhi).b = 0 := rfl
@[simp] lemma one_a : (1 : ZPhi).a = 1 := rfl
@[simp] lemma one_b : (1 : ZPhi).b = 0 := rfl
@[simp] lemma add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
@[simp] lemma sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
@[simp] lemma neg_a (x : ZPhi) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : ZPhi) : (-x).b = -x.b := rfl
@[simp] lemma mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] lemma mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] lemma conj_a (x : ZPhi) : x.conj.a = x.a + x.b := rfl
@[simp] lemma conj_b (x : ZPhi) : x.conj.b = -x.b := rfl

/-- Defining golden quadratic identity `φ² = φ + 1` in `ℤ[φ]`. -/
lemma phi_sq : phi * phi = phi + 1 := by
  ext <;> rfl

/-- Galois conjugation is an involutive ring automorphism on `ℤ[φ]`. -/
lemma conj_involutive (x : ZPhi) : x.conj.conj = x := by
  ext <;> simp [conj]

/-- Galois conjugation preserves addition. -/
lemma conj_add (x y : ZPhi) : (x + y).conj = x.conj + y.conj := by
  ext <;> simp [conj] <;> ring

/-- Galois conjugation preserves multiplication. -/
lemma conj_mul (x y : ZPhi) : (x * y).conj = x.conj * y.conj := by
  ext <;> simp [conj] <;> ring

/-- Exact factorization `x * conj x = ofInt (norm x)`. -/
lemma mul_conj_eq_norm (x : ZPhi) : x * x.conj = ofInt x.norm := by
  ext <;> simp [conj, norm, ofInt] <;> ring

/-- Algebraic norm on `ℤ[φ]` is strictly multiplicative: `N(xy) = N(x) N(y)`. -/
lemma norm_mul (x y : ZPhi) : (x * y).norm = x.norm * y.norm := by
  dsimp [norm, mul]
  ring

/-- Discriminant identity `4 N(z) = (2a + b)² - 5 b²` in `ℤ`. -/
lemma four_mul_norm (z : ZPhi) :
    4 * z.norm = (2 * z.a + z.b) ^ 2 - 5 * z.b ^ 2 := by
  dsimp [norm]
  ring

end ZPhi

/-- Constructive mod-5 infinite descent over `ℕ`: `a² = 5 b²` implies `a = 0 ∧ b = 0`. -/
private lemma five_not_square_nat (a b : ℕ) (h : a ^ 2 = 5 * b ^ 2) : a = 0 ∧ b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_mul,
        OfNat.ofNat_ne_zero, sq_eq_zero_iff, false_or] at h
      exact ⟨rfl, h⟩
    · have h5a : 5 ∣ a ^ 2 := ⟨b ^ 2, h⟩
      have h5prime : Nat.Prime 5 := by decide
      have ha5 : 5 ∣ a := h5prime.dvd_of_dvd_pow h5a
      rcases ha5 with ⟨k, rfl⟩
      have hk_sq : 5 * k ^ 2 = b ^ 2 := by linarith
      have h5b : 5 ∣ b ^ 2 := ⟨k ^ 2, hk_sq.symm⟩
      have hb5 : 5 ∣ b := h5prime.dvd_of_dvd_pow h5b
      rcases hb5 with ⟨m, rfl⟩
      have hkm : k ^ 2 = 5 * m ^ 2 := by linarith
      have hk_lt : k < 5 * k := by omega
      have ⟨hk0, hm0⟩ := ih k hk_lt m hkm
      omega

/-- Irrationality of `√5` over `ℤ`: `a² = 5 b²` forces `a = 0 ∧ b = 0`. -/
lemma five_not_square_int (a b : ℤ) (h : a ^ 2 = 5 * b ^ 2) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs ^ 2 = 5 * b.natAbs ^ 2 := by
    zify
    simpa [sq_abs] using h
  have ⟨ha, hb⟩ := five_not_square_nat a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

/-- Real golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Real conjugate golden ratio `φ̄ = (1 - √5) / 2`. -/
noncomputable def goldenConj : ℝ := (1 - Real.sqrt 5) / 2

/-- Real embedding `evalReal : ℤ[φ] → ℝ` sending `a + b φ` to `(a : ℝ) + (b : ℝ) * φ`. -/
noncomputable def ZPhi.evalReal (x : ZPhi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * goldenRatio

/-- Conjugate real embedding `evalConjReal : ℤ[φ] → ℝ` sending `a + b φ` to `a + b φ̄`. -/
noncomputable def ZPhi.evalConjReal (x : ZPhi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * goldenConj

lemma goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  unfold goldenRatio
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]

/-- Real embedding of a Galois conjugate equals the conjugate real embedding. -/
lemma ZPhi.evalReal_conj (x : ZPhi) : x.conj.evalReal = x.evalConjReal := by
  simp only [ZPhi.evalReal, ZPhi.evalConjReal, ZPhi.conj_a, ZPhi.conj_b, goldenRatio, goldenConj,
    Int.cast_add, Int.cast_neg]
  ring

/-- Product of physical and internal real projections equals the algebraic norm:
`evalReal x * evalConjReal x = (x.norm : ℝ)`. -/
lemma ZPhi.evalReal_mul_evalConjReal (x : ZPhi) :
    x.evalReal * x.evalConjReal = (x.norm : ℝ) := by
  simp only [ZPhi.evalReal, ZPhi.evalConjReal, ZPhi.norm, goldenRatio, goldenConj,
    Int.cast_sub, Int.cast_add, Int.cast_mul]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc
    ((x.a : ℝ) + (x.b : ℝ) * ((1 + Real.sqrt 5) / 2)) *
        ((x.a : ℝ) + (x.b : ℝ) * ((1 - Real.sqrt 5) / 2))
        = (x.a : ℝ) * (x.a : ℝ) + (x.a : ℝ) * (x.b : ℝ) -
            (x.b : ℝ) * (x.b : ℝ) * ((Real.sqrt 5 ^ 2 - 1) / 4) := by ring
    _ = (x.a : ℝ) * (x.a : ℝ) + (x.a : ℝ) * (x.b : ℝ) - (x.b : ℝ) * (x.b : ℝ) := by
          rw [h5]; ring

/-- Injectivity of the real golden embedding `ZPhi.evalReal : ℤ[φ] → ℝ`. -/
lemma evalReal_injective : Function.Injective ZPhi.evalReal := by
  intro x y hxy
  have hdiff : ((2 * (x.a - y.a) + (x.b - y.b) : ℤ) : ℝ) =
      -((x.b - y.b : ℤ) : ℝ) * Real.sqrt 5 := by
    simp only [ZPhi.evalReal, goldenRatio] at hxy
    push_cast
    linarith
  have hsqR : (((2 * (x.a - y.a) + (x.b - y.b) : ℤ) ^ 2 : ℤ) : ℝ) =
      ((5 * (x.b - y.b) ^ 2 : ℤ) : ℝ) := by
    have hsq := congrArg (fun t : ℝ => t ^ 2) hdiff
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      (((2 * (x.a - y.a) + (x.b - y.b) : ℤ) ^ 2 : ℤ) : ℝ)
          = ((2 * (x.a - y.a) + (x.b - y.b) : ℤ) : ℝ) ^ 2 := by push_cast; ring
      _ = (-((x.b - y.b : ℤ) : ℝ) * Real.sqrt 5) ^ 2 := hsq
      _ = ((x.b - y.b : ℤ) : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = ((5 * (x.b - y.b) ^ 2 : ℤ) : ℝ) := by rw [h5]; push_cast; ring
  have hsqZ : (2 * (x.a - y.a) + (x.b - y.b)) ^ 2 = 5 * (x.b - y.b) ^ 2 :=
    Int.cast_injective (α := ℝ) hsqR
  have ⟨hLin, hb⟩ := five_not_square_int _ _ hsqZ
  have ha : x.a - y.a = 0 := by omega
  ext <;> omega

/-!

## B. 4D bulk to 2D boundary holographic bijection and `SL(2, ℤ)` inflation duality

-/

/-- 4D periodic bulk lattice coordinate `ℤ⁴ ≅ A₂ ⊕ A₂` for the cut-and-project superspace. -/
abbrev Bulk4D : Type := ℤ × ℤ × ℤ × ℤ

/-- 2D physical boundary projection `π_∥ : ℤ⁴ → ℤ[φ] × ℤ[φ]`. -/
def projPhys (v : Bulk4D) : ZPhi × ZPhi :=
  (⟨v.1, v.2.1⟩, ⟨v.2.2.1, v.2.2.2⟩)

/-- 2D internal window projection `π_⊥ : ℤ⁴ → ℤ[φ] × ℤ[φ]` via Galois conjugation. -/
def projInt (v : Bulk4D) : ZPhi × ZPhi :=
  (ZPhi.conj ⟨v.1, v.2.1⟩, ZPhi.conj ⟨v.2.2.1, v.2.2.2⟩)

/-- Explicit inverse lifting 2D boundary `ℤ[φ]²` coordinates back to 4D bulk `ℤ⁴`. -/
def liftFrom2D (p : ZPhi × ZPhi) : Bulk4D :=
  (p.1.a, p.1.b, p.2.a, p.2.b)

/-- Exact star-map predicting 2D internal window coordinates from 2D physical boundary
coordinates. -/
def internalFrom2D (p : ZPhi × ZPhi) : ZPhi × ZPhi :=
  (ZPhi.conj p.1, ZPhi.conj p.2)

/-- Lossless 4D bulk to 2D boundary equivalence `Bulk4D ≃ ℤ[φ] × ℤ[φ]`. -/
def holographicEquiv : Bulk4D ≃ ZPhi × ZPhi where
  toFun := projPhys
  invFun := liftFrom2D
  left_inv v := by rcases v with ⟨n0, n1, n2, n3⟩; rfl
  right_inv p := by rcases p with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩; rfl

/-- The star-map on `projPhys` recovers the internal window projection `projInt` identically. -/
lemma internalFrom2D_projPhys (v : Bulk4D) :
    internalFrom2D (projPhys v) = projInt v := rfl

/-- Physical 2D real boundary embedding `ℤ⁴ → ℝ × ℝ` is strictly injective. -/
lemma evalReal2D_projPhys_injective :
    Function.Injective (fun v : Bulk4D => ((projPhys v).1.evalReal, (projPhys v).2.evalReal)) := by
  intro v w h
  have h1 : (projPhys v).1 = (projPhys w).1 := evalReal_injective (Prod.ext_iff.mp h).1
  have h2 : (projPhys v).2 = (projPhys w).2 := evalReal_injective (Prod.ext_iff.mp h).2
  exact holographicEquiv.injective (Prod.ext h1 h2)

/-- Hyperbolic golden `φ²`-inflation operator `M_hat = [[2, 1], [1, 1]] ∈ SL(2, ℤ)`. -/
def hatHyperbolicMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by decide⟩

/-- The square of `M_hat` has trace `7` (`φ⁴ + φ⁻⁴ = 7`) and determinant `1`. -/
lemma hatHyperbolicMatrix_sq_trace :
    Matrix.trace ((hatHyperbolicMatrix * hatHyperbolicMatrix :
      Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 7 := by
  decide

/-- 4D bulk hyperbolic inflation `(a, b) ↦ (a + b, a + 2b)` on both `ℤ²` blocks. -/
def bulkInflate4D (v : Bulk4D) : Bulk4D :=
  (v.1 + v.2.1, v.1 + 2 * v.2.1, v.2.2.1 + v.2.2.2, v.2.2.1 + 2 * v.2.2.2)

/-- Hyperbolic cut-and-project duality: `bulkInflate4D` scales the 2D physical boundary by
`φ² = 1 + φ` while contracting the 2D internal window by `φ⁻² = conj(φ²) = 2 - φ`. -/
lemma bulkInflate4D_duality (v : Bulk4D) :
    let phiSq : ZPhi := ⟨1, 1⟩
    projPhys (bulkInflate4D v) = (phiSq * (projPhys v).1, phiSq * (projPhys v).2) ∧
    projInt (bulkInflate4D v) = (phiSq.conj * (projInt v).1, phiSq.conj * (projInt v).2) ∧
    phiSq * phiSq.conj = 1 := by
  rcases v with ⟨n0, n1, n2, n3⟩
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [projPhys, bulkInflate4D] <;> ring
  · ext <;> simp [projInt, bulkInflate4D, ZPhi.conj] <;> ring
  · ext <;> rfl

/-!

## C. Hat `M_HTPF` substitution spectrum and `φ⁴` chirality reflection ratio

-/

/-- Smith–Myers–Kaplan–Goodman-Strauss (2023) 4-metatile `(H, T, P, F)` substitution matrix. -/
def hatHTPFMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, 1, 2, 2;
     1, 0, 0, 0;
     3, 0, 1, 1;
     3, 0, 2, 3]

/-- Exact cofactor expansion of `det (λ • 1 - hatHTPFMatrix)` over `ℤ`. -/
def hatHTPFCharPoly (lam : ℤ) : ℤ :=
  (-1) * ((lam - 1) * (lam - 3) - (-1) * (-2)) +
  lam * ((lam - 3) * ((lam - 1) * (lam - 3) - (-1) * (-2)) -
         (-2) * ((-3) * (lam - 3) - (-1) * (-3)) +
         (-2) * ((-3) * (-2) - (lam - 1) * (-3)))

/-- Unreflected Hat tile count `(3H + T + 2P + 2F)` in a metatile vector. -/
def unreflectedHats (v : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  3 * v.1 + v.2.1 + 2 * v.2.2.1 + 2 * v.2.2.2

/-- Reflected Hat tile count (`H`) in a metatile vector. -/
def reflectedHats (v : ℤ × ℤ × ℤ × ℤ) : ℤ := v.1

/-- `hatHTPFMatrix` action on `ℤ[φ]⁴` coordinates. -/
def substHTPFZPhi (v : ZPhi × ZPhi × ZPhi × ZPhi) : ZPhi × ZPhi × ZPhi × ZPhi :=
  let c2 := ZPhi.ofInt 2
  let c3 := ZPhi.ofInt 3
  (c3 * v.1 + v.2.1 + c2 * v.2.2.1 + c2 * v.2.2.2,
   v.1,
   c3 * v.1 + v.2.2.1 + v.2.2.2,
   c3 * v.1 + c2 * v.2.2.1 + c3 * v.2.2.2)

/-- Exact Perron eigenvector `(φ⁴, 1, 3φ, 3φ²)` of `hatHTPFMatrix` in `ℤ[φ]⁴`. -/
def perronHTPF : ZPhi × ZPhi × ZPhi × ZPhi :=
  (⟨2, 3⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨3, 3⟩)

/-- Exact cofactor expansion `hatHTPFCharPoly lam` equals `det (λ I - hatHTPFMatrix)`. -/
lemma hatHTPFCharPoly_eq_det (lam : ℤ) :
    hatHTPFCharPoly lam = (Matrix.diagonal (fun _ => lam) - hatHTPFMatrix).det := by
  simp [hatHTPFCharPoly, hatHTPFMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove, Matrix.diagonal_apply]
  ring

/-- Exact factorization `hatHTPFCharPoly λ = (λ² - 7λ + 1)(λ - 1)(λ + 1)`, Perron identity
`M_HTPF · v_PF = φ⁴ · v_PF`, and generation shift `unreflected(v) = reflected(M_HTPF · v)`. -/
lemma hatHTPF_charPoly_and_perron (lam : ℤ) (v : ℤ × ℤ × ℤ × ℤ) :
    hatHTPFCharPoly lam = (lam ^ 2 - 7 * lam + 1) * (lam - 1) * (lam + 1) ∧
    hatHTPFCharPoly 0 = -1 ∧
    (let phi4 := ZPhi.phi ^ 4
     substHTPFZPhi perronHTPF =
       (phi4 * perronHTPF.1, phi4 * perronHTPF.2.1,
        phi4 * perronHTPF.2.2.1, phi4 * perronHTPF.2.2.2)) ∧
    unreflectedHats v = reflectedHats
      (3 * v.1 + v.2.1 + 2 * v.2.2.1 + 2 * v.2.2.2,
       v.1, 3 * v.1 + v.2.2.1 + v.2.2.2, 3 * v.1 + 2 * v.2.2.1 + 3 * v.2.2.2) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · dsimp [hatHTPFCharPoly]; ring
  · have hphi4 : ZPhi.phi ^ 4 = ⟨2, 3⟩ := by decide
    rw [hphi4]
    decide

/-- Exact Hat chirality reflection fraction identity `(1 + φ⁴)(2 - φ) = 3` in `ℤ[φ]`. -/
lemma hat_reflection_fraction_exact :
    (1 + ZPhi.phi ^ 4) * ⟨2, -1⟩ = ZPhi.ofInt 3 := by
  decide

/-- Irrationality of the Hat reflection ratio `φ⁴ = (7 + 3√5)/2`. -/
lemma hat_reflection_ratio_irrational (p q : ℤ) (hq : q ≠ 0) :
    (2 * p - 7 * q) ^ 2 ≠ 45 * q ^ 2 := by
  intro hEq
  have h5 : (2 * p - 7 * q) ^ 2 = 5 * (3 * q) ^ 2 := by linarith
  have ⟨_, h3q⟩ := five_not_square_int (2 * p - 7 * q) (3 * q) h5
  exact hq (by omega)

/-!

## D. `ℤ₂` chirality holonomy obstruction and `OpenSquareLattice` plaquette gauge invariance

-/

/-- Final vertex of a walk `start :: rest`. -/
def walkEnd {V : Type*} (start : V) : List V → V
  | [] => start
  | nxt :: rest => walkEnd nxt rest

/-- Cumulative `ℤ₂` coboundary sum `∑ (orient u_i + orient u_{i+1})` along a walk. -/
def coboundaryWalkSum {V : Type*} (orient : V → ZMod 2) (start : V) : List V → ZMod 2
  | [] => 0
  | nxt :: rest => (orient start + orient nxt) + coboundaryWalkSum orient nxt rest

/-- Cumulative `ℤ₂` chirality cocycle holonomy along a walk. -/
def cocycleWalkSum {V : Type*} (edgeSign : V → V → ZMod 2) (start : V) : List V → ZMod 2
  | [] => 0
  | nxt :: rest => edgeSign start nxt + cocycleWalkSum edgeSign nxt rest

/-- Predicate asserting that a global `ℤ₂` orientation matches every step along a walk. -/
def walkMatchesZ2 {V : Type*} (orient : V → ZMod 2) (edgeSign : V → V → ZMod 2)
    (start : V) : List V → Prop
  | [] => True
  | nxt :: rest =>
    orient start + orient nxt = edgeSign start nxt ∧ walkMatchesZ2 orient edgeSign nxt rest

private lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by
  fin_cases u <;> rfl

private lemma coboundaryWalkSum_telescopes {V : Type*} (orient : V → ZMod 2)
    (start : V) (rest : List V) :
    coboundaryWalkSum orient start rest = orient start + orient (walkEnd start rest) := by
  induction rest generalizing start with
  | nil =>
    simp only [coboundaryWalkSum, walkEnd]
    exact (zmod2_add_self (orient start)).symm
  | cons nxt tl ih =>
    simp only [coboundaryWalkSum, walkEnd]
    rw [ih nxt]
    calc
      (orient start + orient nxt) + (orient nxt + orient (walkEnd nxt tl))
          = orient start + (orient nxt + orient nxt) + orient (walkEnd nxt tl) := by ring
      _ = orient start + 0 + orient (walkEnd nxt tl) := by rw [zmod2_add_self]
      _ = orient start + orient (walkEnd nxt tl) := by ring

private lemma walkMatchesZ2_implies_sum_eq {V : Type*} (orient : V → ZMod 2)
    (edgeSign : V → V → ZMod 2) (start : V) (rest : List V)
    (hMatch : walkMatchesZ2 orient edgeSign start rest) :
    coboundaryWalkSum orient start rest = cocycleWalkSum edgeSign start rest := by
  induction rest generalizing start with
  | nil => rfl
  | cons nxt tl ih =>
    simp only [coboundaryWalkSum, cocycleWalkSum]
    rw [hMatch.1, ih nxt hMatch.2]

/-- `H¹(·, ℤ₂)` chirality holonomy obstruction: any closed loop with non-trivial `ℤ₂`
holonomy (`cocycleWalkSum = 1`) admits no globally consistent `ℤ₂` orientation lift. -/
lemma chirality_holonomy_obstruction {V : Type*} (edgeSign : V → V → ZMod 2)
    (start : V) (rest : List V)
    (hClosed : walkEnd start rest = start)
    (hHolonomy : cocycleWalkSum edgeSign start rest = 1) :
    ¬ ∃ orient : V → ZMod 2, walkMatchesZ2 orient edgeSign start rest := by
  rintro ⟨orient, hMatch⟩
  have hEq := walkMatchesZ2_implies_sum_eq orient edgeSign start rest hMatch
  rw [coboundaryWalkSum_telescopes, hClosed, hHolonomy, zmod2_add_self] at hEq
  exact absurd hEq (by decide)

section OpenSquareZ2Gauge

open LatticeQFT

variable (L : OpenSquareLattice)

/-- Discrete `ℤ₂` site gradient `d₀ : (L.Site → ZMod 2) →+ (L.Link → ZMod 2)` on an
`OpenSquareLattice`. -/
def z2SiteGradient : (L.Site → ZMod 2) →+ (L.Link → ZMod 2) where
  toFun g ℓ := g (L.linkTarget ℓ) + g (L.linkSource ℓ)
  map_zero' := by ext ℓ; simp
  map_add' g₁ g₂ := by ext ℓ; simp only [Pi.add_apply]; ring

/-- Discrete `ℤ₂` plaquette flux `d₁ : (L.Link → ZMod 2) →+ (L.Plaquette → ZMod 2)` summing the
four link spins around each elementary plaquette. -/
def z2PlaquetteFlux : (L.Link → ZMod 2) →+ (L.Plaquette → ZMod 2) where
  toFun α p :=
    α (Sum.inl (p.1, p.2.castSucc)) + α (Sum.inr (p.1.succ, p.2)) +
      α (Sum.inl (p.1, p.2.succ)) + α (Sum.inr (p.1.castSucc, p.2))
  map_zero' := by ext p; simp
  map_add' α₁ α₂ := by ext p; simp only [Pi.add_apply]; ring

/-- Exactness of the `ℤ₂` cochain complex on `OpenSquareLattice`: `d₁ (d₀ g) = 0`. -/
lemma z2PlaquetteFlux_siteGradient (g : L.Site → ZMod 2) :
    z2PlaquetteFlux L (z2SiteGradient L g) = 0 := by
  ext ⟨x, y⟩
  simp only [z2PlaquetteFlux, z2SiteGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    OpenSquareLattice.linkTarget, OpenSquareLattice.linkSource, Pi.zero_apply]
  have h2 : ∀ u : ZMod 2, u * 2 = 0 := fun u => by fin_cases u <;> rfl
  ring_nf
  simp only [h2, add_zero]

/-- Exact `ℤ₂` plaquette gauge invariance on `OpenSquareLattice`: shifting link spins by any
site coboundary `d₀ g` leaves every `ℤ₂` plaquette flux invariant. -/
lemma z2PlaquetteFlux_gauge_invariant (α : L.Link → ZMod 2) (g : L.Site → ZMod 2) :
    z2PlaquetteFlux L (α + z2SiteGradient L g) = z2PlaquetteFlux L α := by
  rw [map_add, z2PlaquetteFlux_siteGradient, add_zero]

end OpenSquareZ2Gauge

/-!

## E. Diophantine norm separation and holographic erasure recovery

-/

/-- Exact Diophantine norm separation on `ℤ[φ]`: every nonzero `z ∈ ℤ[φ]` has `1 ≤ |N(z)|`,
`4 ≤ |(2a + b)² - 5b²|`, and real bulk-internal product `1 ≤ |evalReal z * evalConjReal z|`. -/
lemma zphi_diophantine_norm_lower_bound (z : ZPhi) (hz : z ≠ 0) :
    z.norm ≠ 0 ∧ 1 ≤ z.norm.natAbs ∧ 4 ≤ ((2 * z.a + z.b) ^ 2 - 5 * z.b ^ 2).natAbs ∧
    (1 : ℝ) ≤ |z.evalReal * z.evalConjReal| := by
  have hNe : z.norm ≠ 0 := by
    intro hN
    have hDisc := ZPhi.four_mul_norm z
    rw [hN, mul_zero] at hDisc
    have hSq : (2 * z.a + z.b) ^ 2 = 5 * z.b ^ 2 := by linarith
    have ⟨hLin, hb⟩ := five_not_square_int (2 * z.a + z.b) z.b hSq
    have ha : z.a = 0 := by omega
    exact hz (ZPhi.ext ha hb)
  have hNat : 1 ≤ z.norm.natAbs := Int.natAbs_pos.mpr hNe
  have hFour : 4 ≤ ((2 * z.a + z.b) ^ 2 - 5 * z.b ^ 2).natAbs := by
    rw [← ZPhi.four_mul_norm z, Int.natAbs_mul]
    change 4 ≤ 4 * z.norm.natAbs
    omega
  have hReal : (1 : ℝ) ≤ |z.evalReal * z.evalConjReal| := by
    rw [ZPhi.evalReal_mul_evalConjReal]
    have h1Z : (1 : ℤ) ≤ |z.norm| := Int.one_le_abs hNe
    have h1R : (1 : ℝ) ≤ ((|z.norm| : ℤ) : ℝ) := by exact_mod_cast h1Z
    simpa [Int.cast_abs] using h1R
  exact ⟨hNe, hNat, hFour, hReal⟩

private lemma zphi_eq_of_real_product_lt_one (x y : ZPhi)
    (hLt : |(x - y).evalReal * (x - y).evalConjReal| < 1) : x = y := by
  by_contra hNe
  have hsubNe : x - y ≠ 0 := sub_ne_zero.mpr hNe
  have hGe := (zphi_diophantine_norm_lower_bound (x - y) hsubNe).2.2.2
  linarith

/-- Holographic local erasure unique recovery:
1. Neighbor-edge boundary recovery uniquely reconstructs both `v ∈ Bulk4D` and `projInt v`;
2. Any two bulk candidates `v₁, v₂ ∈ Bulk4D` whose physical-×-internal real discrepancy product
   is strictly below `1` on both coordinates are provably identical (`v₁ = v₂`). -/
lemma hqec_erasure_unique_recovery
    (u v v1 v2 : Bulk4D) (e : ZPhi × ZPhi)
    (hEdge : projPhys v = ((projPhys u).1 + e.1, (projPhys u).2 + e.2))
    (hBound1 : |((projPhys v1).1 - (projPhys v2).1).evalReal *
                ((projPhys v1).1 - (projPhys v2).1).evalConjReal| < 1)
    (hBound2 : |((projPhys v1).2 - (projPhys v2).2).evalReal *
                ((projPhys v1).2 - (projPhys v2).2).evalConjReal| < 1) :
    (v = liftFrom2D ((projPhys u).1 + e.1, (projPhys u).2 + e.2) ∧
     projInt v = internalFrom2D ((projPhys u).1 + e.1, (projPhys u).2 + e.2)) ∧
    v1 = v2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hEdge]
    exact (holographicEquiv.left_inv v).symm
  · rw [← hEdge]
    rfl
  · have hC1 : (projPhys v1).1 = (projPhys v2).1 :=
      zphi_eq_of_real_product_lt_one _ _ hBound1
    have hC2 : (projPhys v1).2 = (projPhys v2).2 :=
      zphi_eq_of_real_product_lt_one _ _ hBound2
    exact holographicEquiv.injective (Prod.ext hC1 hC2)

end QuasicrystalHQEC

end CondensedMatter
