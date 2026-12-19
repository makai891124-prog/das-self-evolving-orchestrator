/-
Copyright (c) 2026 Phase 9 Theoretical Physics Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xinghan Formalization Architect
-/
module

public import Physlib.CondensedMatter.TightBindingChain.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Nat.Fib.Basic
/-!

# The Fibonacci quasicrystal transfer-matrix trace map and Kohmoto invariant

Exact `SL(2, ℝ)` trace recursion, Kohmoto–Fricke–Vogt dynamical invariant conservation,
energy-independence on the 1D Fibonacci tight-binding chain, and Fibonacci-exponent spectral-gap
escape growth.

## i. Overview

In the Kohmoto–Kadanoff–Tang (1983) model of a 1D Fibonacci quasicrystal tight-binding chain, the
transfer matrices across successive Fibonacci approximants satisfy the inflation recursion
`M₀ = A`, `M₁ = B`, `M_{n+2} = Mₙ M_{n+1}` in `SL(2, ℝ)`. By the Fricke–Klein identity
`tr(X Y) + tr(X Y⁻¹) = tr(X) tr(Y)` on `SL(2, ℝ)`, the traces `xₙ = tr(Mₙ)` satisfy the
three-term trace map `x_{n+3} = x_{n+2} x_{n+1} - xₙ`.

We prove that the cubic Fricke–Vogt / Kohmoto polynomial
`I(x, y, z) = x² + y² + z² - x y z - 4` is an exact dynamical invariant of the trace map and
equals the commutator trace defect `tr(A B A⁻¹ B⁻¹) - 2` at every Fibonacci generation `n`. For
two-letter tight-binding transfer matrices with onsite potentials `V_A, V_B`, this invariant
evaluates to `(V_B - V_A)²`, completely independent of both energy `E` and generation `n`.
Finally, we prove the Fibonacci-exponent escape bound `|xₙ| ≥ 2 c^{Fₙ}` whenever an orbit enters
the escape region, certifying spectral-gap divergence governed by the Fibonacci sequence.

## ii. Key results

- `sl2_trace_mul_add_mul_inv` : `tr(X Y) + tr(X Y⁻¹) = tr(X) tr(Y)` for `X, Y ∈ SL(2, ℝ)`.
- `fibTransfer` and `fibTransfer_trace_rec` : `x_{n+3} = x_{n+2} x_{n+1} - xₙ`.
- `kohmotoInvariant` and `kohmotoInvariant_traceMap` : invariance under `(x, y, z) ↦ (y, z, yz - x)`.
- `kohmotoInvariant_fibTransfer_eq_commutator` : `I(xₙ, x_{n+1}, x_{n+2}) = tr(A B A⁻¹ B⁻¹) - 2`.
- `kohmotoInvariant_tightBinding_energy_independent` : `I(xₙ(E), x_{n+1}(E), x_{n+2}(E)) = (V_B - V_A)²`.
- `kohmoto_escape_fibonacci_growth` : `2 * c ^ Nat.fib n ≤ |xₙ|` in the escape region.

## iii. Table of contents

- A. `SL(2, ℝ)` trace identities
- B. Fibonacci transfer-matrix recursion and the trace map
- C. The Kohmoto–Fricke–Vogt invariant and energy independence
- D. Fibonacci-exponent spectral-gap escape bound

## iv. References

* M. Kohmoto, L. P. Kadanoff, and C. Tang, *Localization Problem in One Dimension: Mapping and
  Escape*, Phys. Rev. Lett. 50, 1870 (1983).
* S. Ostlund, R. Pandit, D. Rand, H. J. Schellnhuber, and E. D. Siggia, *One-Dimensional
  Schrödinger Equation with an Almost Periodic Potential*, Phys. Rev. Lett. 50, 1873 (1983).

-/

@[expose] public section

namespace CondensedMatter

namespace FibonacciQuasicrystal

open Matrix

/-!

## A. `SL(2, ℝ)` trace identities

-/

/-- In `SL(2, ℝ)`, the trace of an inverse equals the trace of the matrix itself. -/
lemma sl2_trace_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix.trace ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two, add_comm]

/-- The Fricke–Klein identity on `SL(2, ℝ)`: `tr(X Y) + tr(X Y⁻¹) = tr(X) tr(Y)`. -/
lemma sl2_trace_mul_add_mul_inv (X Y : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix.trace ((X * Y : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) +
      Matrix.trace ((X * Y⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.trace (Y : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The Kohmoto–Fricke–Vogt cubic polynomial `I(x, y, z) = x² + y² + z² - x y z - 4`. -/
def kohmotoInvariant (x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4

/-- On `SL(2, ℝ)`, the Kohmoto polynomial of `(tr A, tr B, tr (A B))` equals the commutator
trace defect `tr(A B A⁻¹ B⁻¹) - 2`. -/
lemma kohmotoInvariant_sl2_eq_commutator (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    kohmotoInvariant (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.trace ((A * B : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.trace (((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)) - 2 := by
  have htr_comm (X Y : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix.trace ((X * Y : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.trace ((Y * X : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]
  have h1 := sl2_trace_mul_add_mul_inv (A * B) (A⁻¹ * B⁻¹)
  have h1a : (A * B) * (A⁻¹ * B⁻¹) = A * B * A⁻¹ * B⁻¹ := by group
  have h1b : (A * B) * (A⁻¹ * B⁻¹)⁻¹ = A * B * B * A := by group
  have h1c : Matrix.trace (((A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.trace (((A * B : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have : A⁻¹ * B⁻¹ = (B * A)⁻¹ := by group
    rw [this, sl2_trace_inv, htr_comm]
  have h1d : Matrix.trace (((A * B * B * A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.trace ((((A * A) * (B * B) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
    calc
      Matrix.trace (((A * B * B * A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ))
          = Matrix.trace ((((A * (B * B)) * A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ)) := by rw [mul_assoc A B B]
      _ = Matrix.trace (((A * (A * (B * B)) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ)) := htr_comm _ _
      _ = Matrix.trace ((((A * A) * (B * B) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ)) := by rw [← mul_assoc A A]
  rw [h1a, h1b, h1c, h1d] at h1
  have h2 := sl2_trace_mul_add_mul_inv (A * A * B) B
  have h2a : A * A * B * B = (A * A) * (B * B) := by group
  have h2b : A * A * B * B⁻¹ = A * A := by group
  rw [h2a, h2b] at h2
  have h3 := sl2_trace_mul_add_mul_inv (A * B) A
  have h3a : Matrix.trace (((A * B * A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.trace (((A * A * B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
    calc
      Matrix.trace (((A * B * A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ))
          = Matrix.trace (((A * (A * B) : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ)) := htr_comm _ _
      _ = Matrix.trace (((A * A * B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ)) := by rw [← mul_assoc A A B]
  have h3b : Matrix.trace (((A * B * A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [htr_comm]
    have : A⁻¹ * (A * B) = B := by group
    rw [this]
  rw [h3a, h3b] at h3
  have h4 := sl2_trace_mul_add_mul_inv A A
  have h4a : Matrix.trace (((A * A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ)) = 2 := by
    rw [mul_inv_cancel]
    simp [Matrix.trace, Matrix.diag]
  rw [h4a] at h4
  unfold kohmotoInvariant
  linear_combination -h1 + h2 + Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℝ) * h3 - h4

/-!

## B. Fibonacci transfer-matrix recursion and the trace map

-/

/-- The Fibonacci-inflation transfer matrix sequence `M₀ = A`, `M₁ = B`, `M_{n+2} = Mₙ * M_{n+1}`. -/
def fibTransfer (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ℕ → Matrix.SpecialLinearGroup (Fin 2) ℝ
  | 0 => A
  | 1 => B
  | n + 2 => fibTransfer A B n * fibTransfer A B (n + 1)

/-- The trace sequence `xₙ = tr(Mₙ)` along the Fibonacci transfer-matrix orbit. -/
def fibTrace (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) : ℝ :=
  Matrix.trace ((fibTransfer A B n : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ)

/-- The Kohmoto–Kadanoff–Tang trace map `T(x, y, z) = (y, z, yz - x)`. -/
def traceMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1, p.2.2, p.2.1 * p.2.2 - p.1)

/-- The Fibonacci transfer-matrix traces obey the exact three-term Kohmoto trace recursion
`x_{n+3} = x_{n+2} * x_{n+1} - xₙ`. -/
lemma fibTrace_rec (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    fibTrace A B (n + 3) = fibTrace A B (n + 2) * fibTrace A B (n + 1) - fibTrace A B n := by
  have hfk := sl2_trace_mul_add_mul_inv (fibTransfer A B (n + 1)) (fibTransfer A B (n + 2))
  have hinv : fibTransfer A B (n + 1) * (fibTransfer A B (n + 2))⁻¹ = (fibTransfer A B n)⁻¹ := by
    change fibTransfer A B (n + 1) * (fibTransfer A B n * fibTransfer A B (n + 1))⁻¹ = _
    rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hinv, sl2_trace_inv] at hfk
  change fibTrace A B (n + 3) + fibTrace A B n = fibTrace A B (n + 1) * fibTrace A B (n + 2) at hfk
  linarith

/-!

## C. The Kohmoto–Fricke–Vogt invariant and energy independence

-/

/-- The Kohmoto–Fricke–Vogt polynomial `I(x, y, z)` is strictly invariant under the trace map. -/
lemma kohmotoInvariant_traceMap (x y z : ℝ) :
    kohmotoInvariant y z (y * z - x) = kohmotoInvariant x y z := by
  unfold kohmotoInvariant
  ring

/-- The Kohmoto invariant is conserved across all Fibonacci generations `n` and equals the
commutator trace defect `tr(A B A⁻¹ B⁻¹) - 2`. -/
lemma kohmotoInvariant_fibTrace (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    kohmotoInvariant (fibTrace A B n) (fibTrace A B (n + 1)) (fibTrace A B (n + 2)) =
      Matrix.trace (((A * B * A⁻¹ * B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)) - 2 := by
  induction n with
  | zero =>
    exact kohmotoInvariant_sl2_eq_commutator A B
  | succ n ih =>
    rw [fibTrace_rec, mul_comm (fibTrace A B (n + 2)) (fibTrace A B (n + 1)),
      kohmotoInvariant_traceMap, ih]

/-- The single-site unimodular transfer matrix `[[E - V, -1], [1, 0]] ∈ SL(2, ℝ)` for a 1D
tight-binding chain at energy `E` and onsite potential `V`. -/
def siteTransferMatrix (E V : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![E - V, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- For the 1D Fibonacci tight-binding chain with onsite potentials `V_A` and `V_B`, the Kohmoto
invariant equals `(V_B - V_A)²` for every energy `E` and every Fibonacci generation `n`. -/
lemma kohmotoInvariant_tightBinding_energy_independent (E V_A V_B : ℝ) (n : ℕ) :
    kohmotoInvariant
        (fibTrace (siteTransferMatrix E V_A) (siteTransferMatrix E V_B) n)
        (fibTrace (siteTransferMatrix E V_A) (siteTransferMatrix E V_B) (n + 1))
        (fibTrace (siteTransferMatrix E V_A) (siteTransferMatrix E V_B) (n + 2)) =
      (V_B - V_A) ^ 2 := by
  rw [kohmotoInvariant_fibTrace, ← kohmotoInvariant_sl2_eq_commutator,
    Matrix.SpecialLinearGroup.coe_mul]
  simp only [kohmotoInvariant, siteTransferMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-!

## D. Fibonacci-exponent spectral-gap escape bound

-/

/-- Inductive escape-region invariant for the Kohmoto trace map: if a sequence satisfying
`x_{n+3} = x_{n+2} x_{n+1} - xₙ` starts in the escape cone `2 ≤ |x₀| ≤ |x₁| ≤ |x₂|` with
`2 c ≤ |x₁|` and `2 c ≤ |x₂|` for `c ≥ 1`, then `|xₙ| ≥ 2 c^{Fₙ}` for all `n`. -/
lemma kohmoto_escape_invariant (x : ℕ → ℝ)
    (hrec : ∀ n, x (n + 3) = x (n + 2) * x (n + 1) - x n)
    (c : ℝ) (hc : 1 ≤ c)
    (h01 : |x 0| ≤ |x 1|) (h12 : |x 1| ≤ |x 2|)
    (hb0 : 2 ≤ |x 0|) (hb1 : 2 * c ≤ |x 1|) (hb2 : 2 * c ≤ |x 2|) :
    ∀ n, |x n| ≤ |x (n + 1)| ∧ |x (n + 1)| ≤ |x (n + 2)| ∧
      2 * c ^ Nat.fib n ≤ |x n| ∧ 2 * c ^ Nat.fib (n + 1) ≤ |x (n + 1)| ∧
      2 * c ^ Nat.fib (n + 2) ≤ |x (n + 2)| := by
  intro n
  induction n with
  | zero =>
    refine ⟨h01, h12, ?_, ?_, ?_⟩
    · simpa [Nat.fib_zero] using hb0
    · simpa [Nat.fib_one] using hb1
    · simpa [Nat.fib_two] using hb2
  | succ n ih =>
    rcases ih with ⟨h01', h12', hb0', hb1', hb2'⟩
    have hc_pow : 1 ≤ c ^ Nat.fib (n + 1) := one_le_pow₀ hc
    have h02' : |x n| ≤ |x (n + 2)| := h01'.trans h12'
    have htri : |x (n + 2)| * |x (n + 1)| - |x n| ≤ |x (n + 3)| := by
      rw [hrec n]
      have h := abs_sub_abs_le_abs_sub (x (n + 2) * x (n + 1)) (x n)
      rwa [abs_mul] at h
    have hmul : |x (n + 2)| * c ^ Nat.fib (n + 1) ≤ |x (n + 3)| := by
      have h1 : |x (n + 2)| * (2 * c ^ Nat.fib (n + 1)) ≤ |x (n + 2)| * |x (n + 1)| :=
        mul_le_mul_of_nonneg_left hb1' (abs_nonneg _)
      have h2 : |x (n + 2)| * c ^ Nat.fib (n + 1) ≤ |x (n + 2)| * (2 * c ^ Nat.fib (n + 1)) - |x n| := by
        nlinarith [abs_nonneg (x (n + 2))]
      linarith
    have hmono : |x (n + 2)| ≤ |x (n + 3)| := by
      have : |x (n + 2)| * 1 ≤ |x (n + 2)| * c ^ Nat.fib (n + 1) :=
        mul_le_mul_of_nonneg_left hc_pow (abs_nonneg _)
      linarith
    have hfib : 2 * c ^ Nat.fib (n + 3) ≤ |x (n + 3)| := by
      have hfib_eq : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
        Nat.fib_add_two (n := n + 1)
      rw [hfib_eq, pow_add, ← mul_assoc, mul_comm (2 * c ^ Nat.fib (n + 1)) (c ^ Nat.fib (n + 2)),
        ← mul_assoc]
      have hstep : (2 * c ^ Nat.fib (n + 2)) * c ^ Nat.fib (n + 1) ≤
          |x (n + 2)| * c ^ Nat.fib (n + 1) :=
        mul_le_mul_of_nonneg_right hb2' (by linarith)
      have hrw : c ^ Nat.fib (n + 2) * 2 * c ^ Nat.fib (n + 1) =
          (2 * c ^ Nat.fib (n + 2)) * c ^ Nat.fib (n + 1) := by ring
      linarith
    exact ⟨h12', hmono, hb1', hb2', hfib⟩

/-- Fibonacci-exponent divergence of `|tr(Mₙ)|` in the Kohmoto escape region: for any `c ≥ 1`,
an orbit entering `2 ≤ |x₀| ≤ |x₁| ≤ |x₂|` with `2 c ≤ |x₁|` satisfies `2 c^{Fₙ} ≤ |xₙ|` for
all `n : ℕ`. -/
lemma kohmoto_escape_fibonacci_growth (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (c : ℝ) (hc : 1 ≤ c)
    (h01 : |fibTrace A B 0| ≤ |fibTrace A B 1|)
    (h12 : |fibTrace A B 1| ≤ |fibTrace A B 2|)
    (hb0 : 2 ≤ |fibTrace A B 0|)
    (hb1 : 2 * c ≤ |fibTrace A B 1|)
    (hb2 : 2 * c ≤ |fibTrace A B 2|)
    (n : ℕ) :
    2 * c ^ Nat.fib n ≤ |fibTrace A B n| :=
  (kohmoto_escape_invariant (fibTrace A B) (fibTrace_rec A B) c hc h01 h12 hb0 hb1 hb2 n).2.2.1

end FibonacciQuasicrystal

end CondensedMatter
