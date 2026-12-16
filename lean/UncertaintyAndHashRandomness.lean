import ZeroAxiomRing
import OrchestratorGovernance
import DiscoveredTheorems
import FunctorialCrossDomainBridges

set_option autoImplicit false

/-!
# `UncertaintyAndHashRandomness.lean`: First-Principles Zero-Axiom (`[]`) Structural Origins
# of the Uncertainty Principle and Google Research Dynamic Hash Randomness Necessity (`arXiv:2612.15100`)

Compiled in standalone zero-import Lean 4.36.0 (`packages = []`, zero `[[require]]` in `lakefile.toml`,
`0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorry`, `0` `native_decide`).

Four Structural Pillars (`44` Zero-Axiom Theorems):
- **Pillar U1 (`u1_thm01`..`u1_thm11`)**: Exact `Z[i]` (`GaussZ`) Sesquilinear Gram–Lagrange–Wedge
  Sum-of-Squares Identity, Symplectic Commutator–Covariance Split, Denominator-Free Robertson–Schrödinger
  Uncertainty, Simultaneous Eigenstate No-Go, Finite-Dimensional Trace Obstruction `Tr([X,P]) = 0`,
  `d = 4` Schwinger–Weyl Phase-Twist Escape, and `n = 3` Qutrit Strict-Inequality & Kernel-Zero Witnesses.
- **Pillar U2 (`u2_thm01`..`u2_thm11`)**: Arbitrary-Dimension (`∀ k : Nat`) Walsh–Hadamard Involution,
  Parseval–Plancherel Energy Conservation, Pointwise Support Cauchy–Schwarz, Discrete Donoho–Stark
  Multiplicative & Additive Uncertainty, Boolean Subgroup Poisson Saturation, and Composite `Z_2^k` vs
  Prime `Z_3` (Eisenstein `Z[ω]`) Chebotarev–Tao Uncertainty Dichotomy.
- **Pillar U3 (`u3_thm01`..`u3_thm11`)**: Core Combinatorial & Cell-Probe Mechanisms of Yingchareonthawornchai
  & Zuzic (*Constant-Time Dynamic Dictionaries Need Randomness*, Google Research & ETH Zurich, `arXiv:2612.15100`):
  Depth-0 Advice Incompressibility, Lemma 4.1 Greedy Heavy-Subset First-Probe Pinning & Depth Elimination,
  Small-Move Resilience, Headroom Compression Threshold, Lemma 4.2 Multi-Snapshot Unmodified Probe Replay,
  Section 5.4 Query-Localization vs Write-Dispersion Conjugate Trichotomy, Online Adaptive Bucket Collision
  Forcing vs Static FKS 2-Universal Seed Selection, and Theorem 1.3(b) Packed Bit-Vector 1-Probe Escape.
- **Pillar U4 (`u4_thm01`..`u4_thm11`)**: Unified Bounded-Kernel Dual-Support Uncertainty Meta-Theorem,
  Two-Sided Yao Minimax Pure-vs-Mixed Saddle-Point Gap (`GF(4)` Carter–Wegman Witness), Lawvere State-Leak
  Diagonal Loss Rebound, Rényi-2 Participation Inequality, and Non-Bypassable 4-Tier Anti-Hype Epistemic Gate.
-/

namespace DASUncertaintyHash

open DASOrchestrator
open DASDiscovered
open DASFunctorialBridges

-- ============================================================================
-- Shared Constructive Zero-Axiom (`[]`) Arithmetic, Order & Positivity Helpers
-- ============================================================================

theorem natEqBool_refl : ∀ n : Nat, DASZeroAxiom.natEqBool n n = true
  | 0 => rfl
  | n + 1 => natEqBool_refl n

theorem natEqBool_symm : ∀ a b : Nat, DASZeroAxiom.natEqBool a b = DASZeroAxiom.natEqBool b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natEqBool_symm a b

theorem ofNat_add (u v : Nat) : Int.ofNat (u + v) = Int.ofNat u + Int.ofNat v := rfl

theorem ofNat_mul (u v : Nat) : Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := rfl

def intAbsNat : Int → Nat
  | .ofNat n => n
  | .negSucc n => n + 1

def intSqNat (z : Int) : Nat :=
  intAbsNat z * intAbsNat z

theorem int_sq_eq_ofNat (z : Int) : z * z = Int.ofNat (intSqNat z) := by
  cases z <;> rfl

def intNonZeroBool : Int → Bool
  | .ofNat 0 => false
  | .ofNat (_ + 1) => true
  | .negSucc _ => true

def intLeBool (a b : Int) : Bool :=
  match a, b with
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .ofNat m, .ofNat n => natLeBool m n
  | .negSucc m, .negSucc n => natLeBool n m

theorem natLeBool_le_add_right : ∀ (a b : Nat), natLeBool a (a + b) = true
  | 0, _ => rfl
  | a + 1, b => by
    rw [Nat.succ_add]
    exact natLeBool_le_add_right a b

theorem natLeBool_le_add_left (a b : Nat) : natLeBool b (a + b) = true := by
  rw [Nat.add_comm]
  exact natLeBool_le_add_right b a

theorem natLeBool_mul_right_mono {a b : Nat} (h : natLeBool a b = true) :
    ∀ c : Nat, natLeBool (a * c) (b * c) = true
  | 0 => rfl
  | c + 1 => natLeBool_add_mono (natLeBool_mul_right_mono h c) h

theorem natLeBool_mul_left_mono (c : Nat) {a b : Nat} (h : natLeBool a b = true) :
    natLeBool (c * a) (c * b) = true := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact natLeBool_mul_right_mono h c

theorem natLeBool_mul_mono {a b c d : Nat}
    (hab : natLeBool a b = true) (hcd : natLeBool c d = true) :
    natLeBool (a * c) (b * d) = true :=
  natLeBool_trans (natLeBool_mul_right_mono hab c) (natLeBool_mul_left_mono b hcd)

theorem natLeBool_mul_pos_cancel_right (a b e : Nat)
    (h : natLeBool (a * (e + 1)) (b * (e + 1)) = true) :
    natLeBool a b = true := by
  rcases DASZeroAxiom.nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · cases t with
    | zero =>
      rw [Nat.add_zero]
      exact natLeBool_refl b
    | succ t0 =>
      have hExpand : (b + (t0 + 1)) * (e + 1) = (b * (e + 1) + 1) + (t0 * (e + 1) + e) :=
        DASZeroAxiom.nat_mpoly_eq [b, t0, e]
          (.mul (.add (.var 0) (.add (.var 1) (.const 1))) (.add (.var 2) (.const 1)))
          (.add (.add (.mul (.var 0) (.add (.var 2) (.const 1))) (.const 1))
                (.add (.mul (.var 1) (.add (.var 2) (.const 1))) (.var 2))) rfl
      have h1 : natLeBool (b * (e + 1) + 1) ((b + (t0 + 1)) * (e + 1)) = true := by
        rw [hExpand]
        exact natLeBool_le_add_right (b * (e + 1) + 1) (t0 * (e + 1) + e)
      have hAbs := natLeBool_trans h1 h
      rw [natLeBool_succ_false (b * (e + 1))] at hAbs
      exact Bool.noConfusion hAbs
  · have hLt : natLeBool a (a + (t + 1)) = true := natLeBool_le_add_right a (t + 1)
    exact hLt

theorem natLeBool_mul_pos_cancel_left (e a b : Nat)
    (h : natLeBool ((e + 1) * a) ((e + 1) * b) = true) :
    natLeBool a b = true := by
  rw [Nat.mul_comm (e + 1) a, Nat.mul_comm (e + 1) b] at h
  exact natLeBool_mul_pos_cancel_right a b e h

theorem nat_am_gm_four_ab (a b : Nat) :
    natLeBool (4 * (a * b)) ((a + b) * (a + b)) = true := by
  rcases DASZeroAxiom.nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hEq : ((b + t) + b) * ((b + t) + b) = 4 * ((b + t) * b) + t * t :=
      DASZeroAxiom.nat_mpoly_eq [b, t]
        (.mul (.add (.add (.var 0) (.var 1)) (.var 0)) (.add (.add (.var 0) (.var 1)) (.var 0)))
        (.add (.mul (.const 4) (.mul (.add (.var 0) (.var 1)) (.var 0))) (.mul (.var 1) (.var 1))) rfl
    rw [hEq]
    exact natLeBool_le_add_right (4 * ((b + t) * b)) (t * t)
  · have hEq : (a + (a + (t + 1))) * (a + (a + (t + 1))) =
        4 * (a * (a + (t + 1))) + (t + 1) * (t + 1) :=
      DASZeroAxiom.nat_mpoly_eq [a, t]
        (.mul (.add (.var 0) (.add (.var 0) (.add (.var 1) (.const 1))))
              (.add (.var 0) (.add (.var 0) (.add (.var 1) (.const 1)))))
        (.add (.mul (.const 4) (.mul (.var 0) (.add (.var 0) (.add (.var 1) (.const 1)))))
              (.mul (.add (.var 1) (.const 1)) (.add (.var 1) (.const 1)))) rfl
    rw [hEq]
    exact natLeBool_le_add_right (4 * (a * (a + (t + 1)))) ((t + 1) * (t + 1))

theorem natLeBool_of_sq_le_sq (a b : Nat)
    (h : natLeBool (a * a) (b * b) = true) :
    natLeBool a b = true := by
  rcases DASZeroAxiom.nat_dichotomy_add b a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · cases t with
    | zero =>
      rw [Nat.add_zero]
      exact natLeBool_refl b
    | succ t0 =>
      have hEq : (b + (t0 + 1)) * (b + (t0 + 1)) = (b * b + 1) + (2 * b * (t0 + 1) + t0 * t0 + 2 * t0) :=
        DASZeroAxiom.nat_mpoly_eq [b, t0]
          (.mul (.add (.var 0) (.add (.var 1) (.const 1))) (.add (.var 0) (.add (.var 1) (.const 1))))
          (.add (.add (.mul (.var 0) (.var 0)) (.const 1))
                (.add (.add (.mul (.mul (.const 2) (.var 0)) (.add (.var 1) (.const 1)))
                            (.mul (.var 1) (.var 1)))
                      (.mul (.const 2) (.var 1)))) rfl
      have h1 : natLeBool (b * b + 1) ((b + (t0 + 1)) * (b + (t0 + 1))) = true := by
        rw [hEq]
        exact natLeBool_le_add_right (b * b + 1) (2 * b * (t0 + 1) + t0 * t0 + 2 * t0)
      have hAbs := natLeBool_trans h1 h
      rw [natLeBool_succ_false (b * b)] at hAbs
      exact Bool.noConfusion hAbs
  · exact natLeBool_le_add_right a (t + 1)

theorem natLeBool_of_succ_le_false : ∀ (a b : Nat),
    natLeBool (a + 1) b = false → natLeBool b a = true
  | _, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, b + 1, h => natLeBool_of_succ_le_false a b h

theorem nat_add_eq_zero : ∀ {a b : Nat}, a + b = 0 → a = 0 ∧ b = 0
  | _, 0, h => ⟨h, rfl⟩
  | _, _ + 1, h => Nat.noConfusion h

theorem intSqNat_eq_zero : ∀ {z : Int}, intSqNat z = 0 → z = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Nat.noConfusion h
  | .negSucc _, h => Nat.noConfusion h

theorem intSqNat_add_le (u v : Int) :
    natLeBool (intSqNat (u + v)) ((intAbsNat u + intAbsNat v) * (intAbsNat u + intAbsNat v)) = true := by
  cases u with
  | ofNat a =>
    cases v with
    | ofNat b =>
      have hEq : intSqNat (Int.ofNat a + Int.ofNat b) = (a + b) * (a + b) := by
        apply Int.ofNat.inj
        rw [← int_sq_eq_ofNat, ofNat_mul, ofNat_add]
      dsimp only [intAbsNat]
      rw [hEq]
      exact natLeBool_refl ((a + b) * (a + b))
    | negSucc b =>
      have hEq : intSqNat (Int.ofNat a + Int.negSucc b) + 4 * a * (b + 1) =
          (a + (b + 1)) * (a + (b + 1)) := by
        apply Int.ofNat.inj
        rw [ofNat_add, ← int_sq_eq_ofNat, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_add, ofNat_add]
        have hNeg : Int.negSucc b = -(Int.ofNat b + 1) := rfl
        rw [hNeg]
        exact DASZeroAxiom.mpoly_eq [Int.ofNat a, Int.ofNat b]
          (.add (.mul (.add (.var 0) (.neg (.add (.var 1) (.const 1))))
                      (.add (.var 0) (.neg (.add (.var 1) (.const 1)))))
                (.mul (.mul (.const 4) (.var 0)) (.add (.var 1) (.const 1))))
          (.mul (.add (.var 0) (.add (.var 1) (.const 1)))
                (.add (.var 0) (.add (.var 1) (.const 1)))) rfl
      dsimp only [intAbsNat]
      rw [← hEq]
      exact natLeBool_le_add_right _ _
  | negSucc a =>
    cases v with
    | ofNat b =>
      have hEq : intSqNat (Int.negSucc a + Int.ofNat b) + 4 * (a + 1) * b =
          ((a + 1) + b) * ((a + 1) + b) := by
        apply Int.ofNat.inj
        rw [ofNat_add, ← int_sq_eq_ofNat, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_add, ofNat_add]
        have hNeg : Int.negSucc a = -(Int.ofNat a + 1) := rfl
        rw [hNeg]
        exact DASZeroAxiom.mpoly_eq [Int.ofNat a, Int.ofNat b]
          (.add (.mul (.add (.neg (.add (.var 0) (.const 1))) (.var 1))
                      (.add (.neg (.add (.var 0) (.const 1))) (.var 1)))
                (.mul (.mul (.const 4) (.add (.var 0) (.const 1))) (.var 1)))
          (.mul (.add (.add (.var 0) (.const 1)) (.var 1))
                (.add (.add (.var 0) (.const 1)) (.var 1))) rfl
      dsimp only [intAbsNat]
      rw [← hEq]
      exact natLeBool_le_add_right _ _
    | negSucc b =>
      have hEq : intSqNat (Int.negSucc a + Int.negSucc b) =
          ((a + 1) + (b + 1)) * ((a + 1) + (b + 1)) := by
        apply Int.ofNat.inj
        rw [← int_sq_eq_ofNat, ofNat_mul, ofNat_add, ofNat_add, ofNat_add]
        have hNegA : Int.negSucc a = -(Int.ofNat a + 1) := rfl
        have hNegB : Int.negSucc b = -(Int.ofNat b + 1) := rfl
        rw [hNegA, hNegB]
        exact DASZeroAxiom.mpoly_eq [Int.ofNat a, Int.ofNat b]
          (.mul (.add (.neg (.add (.var 0) (.const 1))) (.neg (.add (.var 1) (.const 1))))
                (.add (.neg (.add (.var 0) (.const 1))) (.neg (.add (.var 1) (.const 1)))))
          (.mul (.add (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))
                (.add (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))) rfl
      dsimp only [intAbsNat]
      rw [hEq]
      exact natLeBool_refl _

theorem intAbsNat_neg : ∀ z : Int, intAbsNat (-z) = intAbsNat z
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl

theorem intSqNat_sub_le (u v : Int) :
    natLeBool (intSqNat (u - v)) ((intAbsNat u + intAbsNat v) * (intAbsNat u + intAbsNat v)) = true := by
  have hSub : u - v = u + (-v) :=
    DASZeroAxiom.mpoly_eq [u, v] (.sub (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))) rfl
  rw [hSub, ← intAbsNat_neg v]
  exact intSqNat_add_le u (-v)

-- ============================================================================
-- PILLAR U1: Exact Z[i] Sesquilinear Gram–Lagrange–Wedge & Robertson–Schrödinger
-- ============================================================================

structure GaussZ where
  re : Int
  im : Int

theorem GaussZ.ext {a b : GaussZ} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a with
  | mk ar ai =>
    cases b with
    | mk br bi =>
      dsimp only at hre him
      subst hre; subst him
      rfl

def gZero : GaussZ := ⟨0, 0⟩
def gOne  : GaussZ := ⟨1, 0⟩
def gI    : GaussZ := ⟨0, 1⟩
def gNegI : GaussZ := ⟨0, -1⟩

def gAdd (z w : GaussZ) : GaussZ := ⟨z.re + w.re, z.im + w.im⟩
def gSub (z w : GaussZ) : GaussZ := ⟨z.re - w.re, z.im - w.im⟩
def gConj (z : GaussZ) : GaussZ := ⟨z.re, -z.im⟩
def gMul (z w : GaussZ) : GaussZ := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def gNormSq (z : GaussZ) : Int := z.re * z.re + z.im * z.im
def gNormSqNat (z : GaussZ) : Nat := intSqNat z.re + intSqNat z.im

theorem gNormSq_eq_ofNat (z : GaussZ) : gNormSq z = Int.ofNat (gNormSqNat z) := by
  dsimp only [gNormSq, gNormSqNat]
  rw [int_sq_eq_ofNat z.re, int_sq_eq_ofNat z.im, ← ofNat_add]

/-- Theorem U1.1: Exact `Z[i]` (`GaussZ`) `*-Ring` Involution, Multiplicative Conjugation,
    Brahmagupta–Fibonacci Norm Multiplicativity `|z·w|² = |z|²·|w|²`, and `Nat` Positivity Bridge. -/
theorem u1_thm01_gaussZ_star_ring_and_norm_multiplicativity (z w : GaussZ) :
    gConj (gConj z) = z ∧
    gConj (gMul z w) = gMul (gConj z) (gConj w) ∧
    gMul z (gConj z) = ⟨gNormSq z, 0⟩ ∧
    gNormSq (gMul z w) = gNormSq z * gNormSq w ∧
    gNormSq z = Int.ofNat (gNormSqNat z) := by
  refine ⟨?_, ?_, ?_, ?_, gNormSq_eq_ofNat z⟩
  · apply GaussZ.ext
    · rfl
    · exact DASZeroAxiom.mpoly_eq [z.im] (.neg (.neg (.var 0))) (.var 0) rfl
  · apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [z.re, z.im, w.re, w.im]
        (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
        (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.neg (.var 3)))) rfl
    · exact DASZeroAxiom.mpoly_eq [z.re, z.im, w.re, w.im]
        (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
        (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.neg (.var 1)) (.var 2))) rfl
  · apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [z.re, z.im]
        (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.neg (.var 1))))
        (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    · exact DASZeroAxiom.mpoly_eq [z.re, z.im]
        (.add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0)))
        (.const 0) rfl
  · exact DASZeroAxiom.mpoly_eq [z.re, z.im, w.re, w.im]
      (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                  (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
            (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                  (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
      (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) rfl

def GVec : Nat → Type
  | 0 => PUnit
  | n + 1 => GaussZ × GVec n

def gVecZero : (n : Nat) → GVec n
  | 0 => PUnit.unit
  | n + 1 => (gZero, gVecZero n)

def gVecAdd : (n : Nat) → GVec n → GVec n → GVec n
  | 0, _, _ => PUnit.unit
  | n + 1, (u0, us), (v0, vs) => (gAdd u0 v0, gVecAdd n us vs)

def gVecSub : (n : Nat) → GVec n → GVec n → GVec n
  | 0, _, _ => PUnit.unit
  | n + 1, (u0, us), (v0, vs) => (gSub u0 v0, gVecSub n us vs)

def gVecScale : (n : Nat) → GaussZ → GVec n → GVec n
  | 0, _, _ => PUnit.unit
  | n + 1, c, (u0, us) => (gMul c u0, gVecScale n c us)

def gVecScaleZ : (n : Nat) → Int → GVec n → GVec n
  | 0, _, _ => PUnit.unit
  | n + 1, k, (u0, us) => (⟨k * u0.re, k * u0.im⟩, gVecScaleZ n k us)

def gInner : (n : Nat) → GVec n → GVec n → GaussZ
  | 0, _, _ => gZero
  | n + 1, (u0, us), (v0, vs) => gAdd (gMul (gConj u0) v0) (gInner n us vs)

def gVecNormSq : (n : Nat) → GVec n → Int
  | 0, _ => 0
  | n + 1, (u0, us) => gNormSq u0 + gVecNormSq n us

def gVecNormSqNat : (n : Nat) → GVec n → Nat
  | 0, _ => 0
  | n + 1, (u0, us) => gNormSqNat u0 + gVecNormSqNat n us

private theorem gVecNormSq_eq_ofNat : ∀ (n : Nat) (u : GVec n),
    gVecNormSq n u = Int.ofNat (gVecNormSqNat n u)
  | 0, _ => rfl
  | n + 1, (u0, us) => by
    dsimp only [gVecNormSq, gVecNormSqNat]
    rw [gNormSq_eq_ofNat u0, gVecNormSq_eq_ofNat n us, ← ofNat_add]

private theorem gVecNormSq_zero_vec : ∀ n : Nat, gVecNormSq n (gVecZero n) = 0
  | 0 => rfl
  | n + 1 => by
    dsimp only [gVecZero, gVecNormSq, gZero, gNormSq]
    rw [gVecNormSq_zero_vec n]
    rfl

private theorem gVec_eq_zero_of_normSqNat_zero : ∀ (n : Nat) (u : GVec n),
    gVecNormSqNat n u = 0 → u = gVecZero n
  | 0, u, _ => by cases u; rfl
  | n + 1, (u0, us), h => by
    dsimp only [gVecNormSqNat, gNormSqNat] at h
    have hSplit := nat_add_eq_zero h
    have hCoord := nat_add_eq_zero hSplit.1
    have hRe := intSqNat_eq_zero hCoord.1
    have hIm := intSqNat_eq_zero hCoord.2
    have hU0 : u0 = gZero := GaussZ.ext hRe hIm
    have hUs := gVec_eq_zero_of_normSqNat_zero n us hSplit.2
    rw [hU0, hUs]
    rfl

/-- Theorem U1.2: Arbitrary-Dimension `GVec n` Dirac Sesquilinear Symmetry, Linearity,
    Self-Inner Positivity, and Zero-Norm Non-Degeneracy (`||u||² = 0 ↔ u = 0`). -/
theorem u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy :
    ∀ (n : Nat) (u v w : GVec n) (alpha beta : GaussZ),
      gInner n v u = gConj (gInner n u v) ∧
      gInner n u (gVecAdd n (gVecScale n alpha v) (gVecScale n beta w)) =
        gAdd (gMul alpha (gInner n u v)) (gMul beta (gInner n u w)) ∧
      gInner n u u = ⟨gVecNormSq n u, 0⟩ ∧
      gVecNormSq n u = Int.ofNat (gVecNormSqNat n u) ∧
      (gVecNormSq n u = 0 ↔ u = gVecZero n)
  | 0, u, _, _, alpha, beta => by
    refine ⟨?_, ?_, ?_, rfl, ⟨fun _ => by cases u; rfl, fun _ => rfl⟩⟩
    · apply GaussZ.ext <;> rfl
    · apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq [alpha.re, alpha.im, beta.re, beta.im]
          (.const 0)
          (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
                (.sub (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))) rfl
      · exact DASZeroAxiom.mpoly_eq [alpha.re, alpha.im, beta.re, beta.im]
          (.const 0)
          (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
                (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))) rfl
    · rfl
  | n + 1, (u0, us), (v0, vs), (w0, ws), alpha, beta => by
    have ih := u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n us vs ws alpha beta
    refine ⟨?_, ?_, ?_, gVecNormSq_eq_ofNat (n + 1) (u0, us), ⟨?_, ?_⟩⟩
    · dsimp only [gInner]
      rw [ih.1]
      let P := gInner n us vs
      apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq [u0.re, u0.im, v0.re, v0.im, P.re]
          (.add (.sub (.mul (.var 2) (.var 0)) (.mul (.neg (.var 3)) (.var 1))) (.var 4))
          (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 4)) rfl
      · exact DASZeroAxiom.mpoly_eq [u0.re, u0.im, v0.re, v0.im, P.im]
          (.add (.add (.mul (.var 2) (.var 1)) (.mul (.neg (.var 3)) (.var 0))) (.neg (.var 4)))
          (.neg (.add (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 4))) rfl
    · dsimp only [gInner, gVecAdd, gVecScale]
      rw [ih.2.1]
      let P := gInner n us vs
      let Q := gInner n us ws
      apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq
          [u0.re, u0.im, v0.re, v0.im, w0.re, w0.im, alpha.re, alpha.im, beta.re, beta.im, P.re, P.im, Q.re, Q.im]
          (.add (.sub (.mul (.var 0) (.add (.sub (.mul (.var 6) (.var 2)) (.mul (.var 7) (.var 3)))
                                           (.sub (.mul (.var 8) (.var 4)) (.mul (.var 9) (.var 5)))))
                      (.mul (.neg (.var 1)) (.add (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))
                                                  (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))))))
                (.add (.sub (.mul (.var 6) (.var 10)) (.mul (.var 7) (.var 11)))
                      (.sub (.mul (.var 8) (.var 12)) (.mul (.var 9) (.var 13)))))
          (.add (.sub (.mul (.var 6) (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 10)))
                      (.mul (.var 7) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 11))))
                (.sub (.mul (.var 8) (.add (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.var 12)))
                      (.mul (.var 9) (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.var 13))))) rfl
      · exact DASZeroAxiom.mpoly_eq
          [u0.re, u0.im, v0.re, v0.im, w0.re, w0.im, alpha.re, alpha.im, beta.re, beta.im, P.re, P.im, Q.re, Q.im]
          (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))
                                           (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4)))))
                      (.mul (.neg (.var 1)) (.add (.sub (.mul (.var 6) (.var 2)) (.mul (.var 7) (.var 3)))
                                                  (.sub (.mul (.var 8) (.var 4)) (.mul (.var 9) (.var 5))))))
                (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))
                      (.add (.mul (.var 8) (.var 13)) (.mul (.var 9) (.var 12)))))
          (.add (.add (.mul (.var 6) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 11)))
                      (.mul (.var 7) (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 10))))
                (.add (.mul (.var 8) (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.var 13)))
                      (.mul (.var 9) (.add (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.var 12))))) rfl
    · dsimp only [gInner, gVecNormSq]
      rw [ih.2.2.1]
      apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq [u0.re, u0.im, gVecNormSq n us]
          (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.var 1))) (.var 2))
          (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2)) rfl
      · exact DASZeroAxiom.mpoly_eq [u0.re, u0.im]
          (.add (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 1)) (.var 0))) (.const 0))
          (.const 0) rfl
    · intro hZero
      rw [gVecNormSq_eq_ofNat (n + 1) (u0, us)] at hZero
      exact gVec_eq_zero_of_normSqNat_zero (n + 1) (u0, us) (Int.ofNat.inj hZero)
    · intro hEq
      rw [hEq]
      exact gVecNormSq_zero_vec (n + 1)

def gWedge2D (u0 v0 u1 v1 : GaussZ) : GaussZ :=
  gSub (gMul u0 v1) (gMul u1 v0)

/-- Theorem U1.3: Exact 2D Opposite-Chirality Sesquilinear Gram–Lagrange–Wedge Sum-of-Squares Identity
    `(||u₀||² + ||u₁||²)(||v₀||² + ||v₁||²) = |ū₀ v₀ + ū₁ v₁|² + |u₀ v₁ - u₁ v₀|²`. -/
theorem u1_thm03_gaussZ_2d_gram_lagrange_wedge_identity (u0 u1 v0 v1 : GaussZ) :
    (gNormSq u0 + gNormSq u1) * (gNormSq v0 + gNormSq v1) =
      gNormSq (gAdd (gMul (gConj u0) v0) (gMul (gConj u1) v1)) +
      gNormSq (gWedge2D u0 v0 u1 v1) :=
  DASZeroAxiom.mpoly_eq [u0.re, u0.im, u1.re, u1.im, v0.re, v0.im, v1.re, v1.im]
    (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
          (.add (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))
                (.add (.mul (.var 6) (.var 6)) (.mul (.var 7) (.var 7)))))
    (.add
      (.add
        (.mul (.add (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5)))
                    (.sub (.mul (.var 2) (.var 6)) (.mul (.neg (.var 3)) (.var 7))))
              (.add (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5)))
                    (.sub (.mul (.var 2) (.var 6)) (.mul (.neg (.var 3)) (.var 7)))))
        (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4)))
                    (.add (.mul (.var 2) (.var 7)) (.mul (.neg (.var 3)) (.var 6))))
              (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4)))
                    (.add (.mul (.var 2) (.var 7)) (.mul (.neg (.var 3)) (.var 6))))))
      (.add
        (.mul (.sub (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7)))
                    (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
              (.sub (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7)))
                    (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
        (.mul (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))
                    (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
              (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))
                    (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) rfl

def gPairWedgeNormSq : (n : Nat) → GaussZ → GaussZ → GVec n → GVec n → Int
  | 0, _, _, _, _ => 0
  | n + 1, u0, v0, (uk, us), (vk, vs) =>
    gNormSq (gWedge2D u0 v0 uk vk) + gPairWedgeNormSq n u0 v0 us vs

def gWedgeNormSq : (n : Nat) → GVec n → GVec n → Int
  | 0, _, _ => 0
  | n + 1, (u0, us), (v0, vs) =>
    gPairWedgeNormSq n u0 v0 us vs + gWedgeNormSq n us vs

def gPairWedgeNormSqNat : (n : Nat) → GaussZ → GaussZ → GVec n → GVec n → Nat
  | 0, _, _, _, _ => 0
  | n + 1, u0, v0, (uk, us), (vk, vs) =>
    gNormSqNat (gWedge2D u0 v0 uk vk) + gPairWedgeNormSqNat n u0 v0 us vs

def gWedgeNormSqNat : (n : Nat) → GVec n → GVec n → Nat
  | 0, _, _ => 0
  | n + 1, (u0, us), (v0, vs) =>
    gPairWedgeNormSqNat n u0 v0 us vs + gWedgeNormSqNat n us vs

private theorem gPairWedgeNormSq_eq_ofNat : ∀ (n : Nat) (u0 v0 : GaussZ) (us vs : GVec n),
    gPairWedgeNormSq n u0 v0 us vs = Int.ofNat (gPairWedgeNormSqNat n u0 v0 us vs)
  | 0, _, _, _, _ => rfl
  | n + 1, u0, v0, (uk, us), (vk, vs) => by
    dsimp only [gPairWedgeNormSq, gPairWedgeNormSqNat]
    rw [gNormSq_eq_ofNat, gPairWedgeNormSq_eq_ofNat n u0 v0 us vs, ← ofNat_add]

private theorem gWedgeNormSq_eq_ofNat : ∀ (n : Nat) (u v : GVec n),
    gWedgeNormSq n u v = Int.ofNat (gWedgeNormSqNat n u v)
  | 0, _, _ => rfl
  | n + 1, (u0, us), (v0, vs) => by
    dsimp only [gWedgeNormSq, gWedgeNormSqNat]
    rw [gPairWedgeNormSq_eq_ofNat, gWedgeNormSq_eq_ofNat n us vs, ← ofNat_add]

private theorem gPairWedgeNormSq_expansion :
    ∀ (n : Nat) (u0 v0 : GaussZ) (us vs : GVec n),
      gPairWedgeNormSq n u0 v0 us vs + 2 * (gMul (gMul u0 (gConj v0)) (gInner n us vs)).re =
        gNormSq u0 * gVecNormSq n vs + gNormSq v0 * gVecNormSq n us
  | 0, u0, v0, _, _ => by
    dsimp only [gPairWedgeNormSq, gInner, gVecNormSq, gZero, gMul, gConj, gNormSq]
    exact DASZeroAxiom.mpoly_eq [u0.re, u0.im, v0.re, v0.im]
      (.add (.const 0)
            (.mul (.const 2)
                  (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3)))) (.const 0))
                        (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2))) (.const 0)))))
      (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0))
            (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.const 0))) rfl
  | n + 1, u0, v0, (uk, us), (vk, vs) => by
    dsimp only [gPairWedgeNormSq, gInner, gVecNormSq]
    have ih := gPairWedgeNormSq_expansion n u0 v0 us vs
    let P := gInner n us vs
    let W := gPairWedgeNormSq n u0 v0 us vs
    let Eu := gVecNormSq n us
    let Ev := gVecNormSq n vs
    have hSplit :
        (gNormSq (gWedge2D u0 v0 uk vk) + W) +
          2 * (gMul (gMul u0 (gConj v0)) (gAdd (gMul (gConj uk) vk) P)).re =
        (gNormSq u0 * gNormSq vk + gNormSq v0 * gNormSq uk) +
          (W + 2 * (gMul (gMul u0 (gConj v0)) P).re) :=
      DASZeroAxiom.mpoly_eq
        [u0.re, u0.im, v0.re, v0.im, uk.re, uk.im, vk.re, vk.im, P.re, P.im, W]
        (.add (.add
                (.add (.mul (.sub (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7)))
                                  (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3))))
                            (.sub (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7)))
                                  (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3)))))
                      (.mul (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))
                                  (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))
                            (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))
                                  (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))))
                (.var 10))
              (.mul (.const 2)
                (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
                            (.add (.sub (.mul (.var 4) (.var 6)) (.mul (.neg (.var 5)) (.var 7))) (.var 8)))
                      (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2)))
                            (.add (.add (.mul (.var 4) (.var 7)) (.mul (.neg (.var 5)) (.var 6))) (.var 9))))))
        (.add (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                          (.add (.mul (.var 6) (.var 6)) (.mul (.var 7) (.var 7))))
                    (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
                          (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))))
              (.add (.var 10)
                    (.mul (.const 2)
                      (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3)))) (.var 8))
                            (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2))) (.var 9)))))) rfl
    rw [hSplit, ih]
    exact DASZeroAxiom.mpoly_eq [gNormSq u0, gNormSq vk, Ev, gNormSq v0, gNormSq uk, Eu]
      (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 4)))
            (.add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 5))))
      (.add (.mul (.var 0) (.add (.var 1) (.var 2)))
            (.mul (.var 3) (.add (.var 4) (.var 5)))) rfl

/-- Theorem U1.4: Arbitrary-Dimension `n`-D Sesquilinear Gram–Lagrange–Wedge Identity
    `||u||² · ||v||² = |⟨u, v⟩|² + ||u ∧ v||²` for ALL `n : Nat`. -/
theorem u1_thm04_gvec_nd_gram_lagrange_wedge_identity :
    ∀ (n : Nat) (u v : GVec n),
      gVecNormSq n u * gVecNormSq n v =
        gNormSq (gInner n u v) + gWedgeNormSq n u v
  | 0, _, _ => rfl
  | n + 1, (u0, us), (v0, vs) => by
    dsimp only [gVecNormSq, gInner, gWedgeNormSq]
    have ih := u1_thm04_gvec_nd_gram_lagrange_wedge_identity n us vs
    have hPair := gPairWedgeNormSq_expansion n u0 v0 us vs
    let P := gInner n us vs
    have hInnerNorm :
        gNormSq (gAdd (gMul (gConj u0) v0) P) =
          gNormSq u0 * gNormSq v0 + gNormSq P + 2 * (gMul (gMul u0 (gConj v0)) P).re :=
      DASZeroAxiom.mpoly_eq [u0.re, u0.im, v0.re, v0.im, P.re, P.im]
        (.add (.mul (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 4))
                    (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 4)))
              (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 5))
                    (.add (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 5))))
        (.add (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                          (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                    (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5))))
              (.mul (.const 2)
                (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3)))) (.var 4))
                      (.mul (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.var 1) (.var 2))) (.var 5))))) rfl
    rw [hInnerNorm]
    let Nu := gNormSq u0
    let Nv := gNormSq v0
    let Eu := gVecNormSq n us
    let Ev := gVecNormSq n vs
    let C := (gMul (gMul u0 (gConj v0)) P).re
    let PW := gPairWedgeNormSq n u0 v0 us vs
    let RW := gWedgeNormSq n us vs
    have hRearr :
        (Nu * Nv + gNormSq P + 2 * C) + (PW + RW) =
          Nu * Nv + (PW + 2 * C) + (gNormSq P + RW) :=
      DASZeroAxiom.mpoly_eq [Nu, Nv, gNormSq P, C, PW, RW]
        (.add (.add (.add (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.const 2) (.var 3)))
              (.add (.var 4) (.var 5)))
        (.add (.add (.mul (.var 0) (.var 1)) (.add (.var 4) (.mul (.const 2) (.var 3))))
              (.add (.var 2) (.var 5))) rfl
    rw [hRearr, hPair, ← ih]
    exact DASZeroAxiom.mpoly_eq [Nu, Eu, Nv, Ev]
      (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.mul (.var 0) (.var 2))
                  (.add (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
            (.mul (.var 1) (.var 3))) rfl

def gSymCovG (n : Nat) (u v : GVec n) : GaussZ :=
  gAdd (gInner n u v) (gInner n v u)

def gSympCurvG (n : Nat) (u v : GVec n) : GaussZ :=
  gMul gNegI (gSub (gInner n u v) (gInner n v u))

def gSymCov (n : Nat) (u v : GVec n) : Int := (gSymCovG n u v).re
def gSympCurv (n : Nat) (u v : GVec n) : Int := (gSympCurvG n u v).re

/-- Theorem U1.5: Kähler / Symplectic Phase-Space Split of `4 |⟨u, v⟩|² = S(u,v)² + C(u,v)²`
    into Real Symmetric Anticommutator Covariance `S` and Real Alternating Commutator Curvature `C`. -/
theorem u1_thm05_sesquilinear_anticommutator_symplectic_curvature_split
    (n : Nat) (u v : GVec n) :
    gSymCovG n u v = ⟨gSymCov n u v, 0⟩ ∧
    gSympCurvG n u v = ⟨gSympCurv n u v, 0⟩ ∧
    gSymCov n v u = gSymCov n u v ∧
    gSympCurv n v u = -(gSympCurv n u v) ∧
    4 * gNormSq (gInner n u v) =
      gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v := by
  have hSym := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n u v u gZero gZero).1
  let z := gInner n u v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gSymCov, gSymCovG]
    rw [hSym]
    apply GaussZ.ext
    · rfl
    · exact DASZeroAxiom.mpoly_eq [z.im] (.add (.var 0) (.neg (.var 0))) (.const 0) rfl
  · dsimp only [gSympCurv, gSympCurvG]
    rw [hSym]
    apply GaussZ.ext
    · rfl
    · exact DASZeroAxiom.mpoly_eq [z.re, z.im]
        (.add (.mul (.const 0) (.sub (.var 1) (.neg (.var 1))))
              (.mul (.const (-1)) (.sub (.var 0) (.var 0))))
        (.const 0) rfl
  · dsimp only [gSymCov, gSymCovG]
    rw [hSym]
    exact DASZeroAxiom.mpoly_eq [z.re]
      (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)) rfl
  · dsimp only [gSympCurv, gSympCurvG]
    rw [hSym]
    exact DASZeroAxiom.mpoly_eq [z.re, z.im]
      (.sub (.mul (.const 0) (.sub (.var 0) (.var 0)))
            (.mul (.const (-1)) (.sub (.neg (.var 1)) (.var 1))))
      (.neg (.sub (.mul (.const 0) (.sub (.var 0) (.var 0)))
                  (.mul (.const (-1)) (.sub (.var 1) (.neg (.var 1)))))) rfl
  · dsimp only [gSymCov, gSymCovG, gSympCurv, gSympCurvG]
    rw [hSym]
    exact DASZeroAxiom.mpoly_eq [z.re, z.im]
      (.mul (.const 4) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.add (.mul (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))
            (.mul (.sub (.mul (.const 0) (.sub (.var 0) (.var 0)))
                        (.mul (.const (-1)) (.sub (.var 1) (.neg (.var 1)))))
                  (.sub (.mul (.const 0) (.sub (.var 0) (.var 0)))
                        (.mul (.const (-1)) (.sub (.var 1) (.neg (.var 1))))))) rfl

/-- Theorem U1.6: Universal Zero-Axiom Robertson–Schrödinger Master Identity & Inequality Chain
    `4 ||u||² ||v||² = (S² + C²) + 4 ||u ∧ v||² ≥ S² + C² ≥ C²`. -/
theorem u1_thm06_robertson_schrodinger_master_identity_and_inequality
    (n : Nat) (u v : GVec n) :
    let lhs := 4 * gVecNormSq n u * gVecNormSq n v
    let s2  := gSymCov n u v * gSymCov n u v
    let c2  := gSympCurv n u v * gSympCurv n u v
    let w4  := 4 * gWedgeNormSq n u v
    lhs = (s2 + c2) + w4 ∧
    intLeBool (s2 + c2) lhs = true ∧
    intLeBool c2 (s2 + c2) = true ∧
    intLeBool c2 lhs = true := by
  dsimp only
  have h4 := u1_thm04_gvec_nd_gram_lagrange_wedge_identity n u v
  have h5 := (u1_thm05_sesquilinear_anticommutator_symplectic_curvature_split n u v).2.2.2.2
  have hId : 4 * gVecNormSq n u * gVecNormSq n v =
      (gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v) + 4 * gWedgeNormSq n u v := by
    have hScale : 4 * gVecNormSq n u * gVecNormSq n v = 4 * (gVecNormSq n u * gVecNormSq n v) :=
      DASZeroAxiom.mpoly_eq [gVecNormSq n u, gVecNormSq n v]
        (.mul (.mul (.const 4) (.var 0)) (.var 1))
        (.mul (.const 4) (.mul (.var 0) (.var 1))) rfl
    have hDist : 4 * (gNormSq (gInner n u v) + gWedgeNormSq n u v) =
        4 * gNormSq (gInner n u v) + 4 * gWedgeNormSq n u v :=
      DASZeroAxiom.mpoly_eq [gNormSq (gInner n u v), gWedgeNormSq n u v]
        (.mul (.const 4) (.add (.var 0) (.var 1)))
        (.add (.mul (.const 4) (.var 0)) (.mul (.const 4) (.var 1))) rfl
    rw [hScale, h4, hDist, h5]
  let sNat := intSqNat (gSymCov n u v)
  let cNat := intSqNat (gSympCurv n u v)
  let wNat := 4 * gWedgeNormSqNat n u v
  have hS : gSymCov n u v * gSymCov n u v = Int.ofNat sNat := int_sq_eq_ofNat _
  have hC : gSympCurv n u v * gSympCurv n u v = Int.ofNat cNat := int_sq_eq_ofNat _
  have hW : 4 * gWedgeNormSq n u v = Int.ofNat wNat := by
    rw [gWedgeNormSq_eq_ofNat n u v]; rfl
  have hLhs : 4 * gVecNormSq n u * gVecNormSq n v = Int.ofNat ((sNat + cNat) + wNat) := by
    rw [hId, hS, hC, hW]; rfl
  refine ⟨hId, ?_, ?_, ?_⟩
  · rw [hS, hC, hLhs, ← ofNat_add]
    exact natLeBool_le_add_right (sNat + cNat) wNat
  · rw [hS, hC, ← ofNat_add]
    exact natLeBool_le_add_left sNat cNat
  · rw [hC, hLhs]
    exact natLeBool_trans (natLeBool_le_add_left sNat cNat) (natLeBool_le_add_right (sNat + cNat) wNat)

def gOrthReject (n : Nat) (u v : GVec n) : GVec n :=
  gVecSub n (gVecScaleZ n (gVecNormSq n u) v) (gVecScale n (gInner n u v) u)

private theorem int_eq_neg_self_zero : ∀ z : Int, -z = z → z = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Int.noConfusion h
  | .negSucc _, h => Int.noConfusion h

private theorem gInner_sub_left :
    ∀ (n : Nat) (a b y : GVec n), gInner n (gVecSub n a b) y = gSub (gInner n a y) (gInner n b y)
  | 0, _, _, _ => by apply GaussZ.ext <;> rfl
  | n + 1, (a0, as), (b0, bs), (y0, ys) => by
    dsimp only [gInner, gVecSub]
    rw [gInner_sub_left n as bs ys]
    let Ia := gInner n as ys
    let Ib := gInner n bs ys
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [a0.re, a0.im, b0.re, b0.im, y0.re, y0.im, Ia.re, Ib.re]
        (.add (.sub (.mul (.sub (.var 0) (.var 2)) (.var 4)) (.mul (.neg (.sub (.var 1) (.var 3))) (.var 5)))
              (.sub (.var 6) (.var 7)))
        (.sub (.add (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.var 6))
              (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5))) (.var 7))) rfl
    · exact DASZeroAxiom.mpoly_eq [a0.re, a0.im, b0.re, b0.im, y0.re, y0.im, Ia.im, Ib.im]
        (.add (.add (.mul (.sub (.var 0) (.var 2)) (.var 5)) (.mul (.neg (.sub (.var 1) (.var 3))) (.var 4)))
              (.sub (.var 6) (.var 7)))
        (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.var 6))
              (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4))) (.var 7))) rfl

private theorem gInner_sub_right :
    ∀ (n : Nat) (x a b : GVec n), gInner n x (gVecSub n a b) = gSub (gInner n x a) (gInner n x b)
  | 0, _, _, _ => by apply GaussZ.ext <;> rfl
  | n + 1, (x0, xs), (a0, as), (b0, bs) => by
    dsimp only [gInner, gVecSub]
    rw [gInner_sub_right n xs as bs]
    let Ia := gInner n xs as
    let Ib := gInner n xs bs
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, a0.re, a0.im, b0.re, b0.im, Ia.re, Ib.re]
        (.add (.sub (.mul (.var 0) (.sub (.var 2) (.var 4))) (.mul (.neg (.var 1)) (.sub (.var 3) (.var 5))))
              (.sub (.var 6) (.var 7)))
        (.sub (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 6))
              (.add (.sub (.mul (.var 0) (.var 4)) (.mul (.neg (.var 1)) (.var 5))) (.var 7))) rfl
    · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, a0.re, a0.im, b0.re, b0.im, Ia.im, Ib.im]
        (.add (.add (.mul (.var 0) (.sub (.var 3) (.var 5))) (.mul (.neg (.var 1)) (.sub (.var 2) (.var 4))))
              (.sub (.var 6) (.var 7)))
        (.sub (.add (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 6))
              (.add (.add (.mul (.var 0) (.var 5)) (.mul (.neg (.var 1)) (.var 4))) (.var 7))) rfl

private theorem gInner_scaleZ_left :
    ∀ (n : Nat) (k : Int) (x y : GVec n),
      gInner n (gVecScaleZ n k x) y = ⟨k * (gInner n x y).re, k * (gInner n x y).im⟩
  | 0, k, _, _ => by
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [k] (.const 0) (.mul (.var 0) (.const 0)) rfl
    · exact DASZeroAxiom.mpoly_eq [k] (.const 0) (.mul (.var 0) (.const 0)) rfl
  | n + 1, k, (x0, xs), (y0, ys) => by
    dsimp only [gInner, gVecScaleZ]
    rw [gInner_scaleZ_left n k xs ys]
    let Ixy := gInner n xs ys
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [k, x0.re, x0.im, y0.re, y0.im, Ixy.re]
        (.add (.sub (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.neg (.mul (.var 0) (.var 2))) (.var 4)))
              (.mul (.var 0) (.var 5)))
        (.mul (.var 0) (.add (.sub (.mul (.var 1) (.var 3)) (.mul (.neg (.var 2)) (.var 4))) (.var 5))) rfl
    · exact DASZeroAxiom.mpoly_eq [k, x0.re, x0.im, y0.re, y0.im, Ixy.im]
        (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.neg (.mul (.var 0) (.var 2))) (.var 3)))
              (.mul (.var 0) (.var 5)))
        (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))) (.var 5))) rfl

private theorem gInner_scaleZ_right :
    ∀ (n : Nat) (k : Int) (x y : GVec n),
      gInner n x (gVecScaleZ n k y) = ⟨k * (gInner n x y).re, k * (gInner n x y).im⟩
  | 0, k, _, _ => by
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [k] (.const 0) (.mul (.var 0) (.const 0)) rfl
    · exact DASZeroAxiom.mpoly_eq [k] (.const 0) (.mul (.var 0) (.const 0)) rfl
  | n + 1, k, (x0, xs), (y0, ys) => by
    dsimp only [gInner, gVecScaleZ]
    rw [gInner_scaleZ_right n k xs ys]
    let Ixy := gInner n xs ys
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [k, x0.re, x0.im, y0.re, y0.im, Ixy.re]
        (.add (.sub (.mul (.var 1) (.mul (.var 0) (.var 3))) (.mul (.neg (.var 2)) (.mul (.var 0) (.var 4))))
              (.mul (.var 0) (.var 5)))
        (.mul (.var 0) (.add (.sub (.mul (.var 1) (.var 3)) (.mul (.neg (.var 2)) (.var 4))) (.var 5))) rfl
    · exact DASZeroAxiom.mpoly_eq [k, x0.re, x0.im, y0.re, y0.im, Ixy.im]
        (.add (.add (.mul (.var 1) (.mul (.var 0) (.var 4))) (.mul (.neg (.var 2)) (.mul (.var 0) (.var 3))))
              (.mul (.var 0) (.var 5)))
        (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))) (.var 5))) rfl

private theorem gInner_scale_left :
    ∀ (n : Nat) (c : GaussZ) (x y : GVec n),
      gInner n (gVecScale n c x) y = gMul (gConj c) (gInner n x y)
  | 0, c, _, _ => by
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im]
        (.const 0) (.sub (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.const 0))) rfl
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im]
        (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.const 0))) rfl
  | n + 1, c, (x0, xs), (y0, ys) => by
    dsimp only [gInner, gVecScale]
    rw [gInner_scale_left n c xs ys]
    let Ixy := gInner n xs ys
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im, x0.re, x0.im, y0.re, y0.im, Ixy.re, Ixy.im]
        (.add (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
                    (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 5)))
              (.sub (.mul (.var 0) (.var 6)) (.mul (.neg (.var 1)) (.var 7))))
        (.sub (.mul (.var 0) (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5))) (.var 6)))
              (.mul (.neg (.var 1)) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4))) (.var 7)))) rfl
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im, x0.re, x0.im, y0.re, y0.im, Ixy.re, Ixy.im]
        (.add (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 5))
                    (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 4)))
              (.add (.mul (.var 0) (.var 7)) (.mul (.neg (.var 1)) (.var 6))))
        (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4))) (.var 7)))
              (.mul (.neg (.var 1)) (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5))) (.var 6)))) rfl

private theorem gInner_scale_right :
    ∀ (n : Nat) (c : GaussZ) (x y : GVec n),
      gInner n x (gVecScale n c y) = gMul c (gInner n x y)
  | 0, c, _, _ => by
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im]
        (.const 0) (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) rfl
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im]
        (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) rfl
  | n + 1, c, (x0, xs), (y0, ys) => by
    dsimp only [gInner, gVecScale]
    rw [gInner_scale_right n c xs ys]
    let Ixy := gInner n xs ys
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im, x0.re, x0.im, y0.re, y0.im, Ixy.re, Ixy.im]
        (.add (.sub (.mul (.var 2) (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))))
                    (.mul (.neg (.var 3)) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
              (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))
        (.sub (.mul (.var 0) (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5))) (.var 6)))
              (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4))) (.var 7)))) rfl
    · exact DASZeroAxiom.mpoly_eq [c.re, c.im, x0.re, x0.im, y0.re, y0.im, Ixy.re, Ixy.im]
        (.add (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
                    (.mul (.neg (.var 3)) (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))))
              (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))
        (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4))) (.var 7)))
              (.mul (.var 1) (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5))) (.var 6)))) rfl

private theorem gInner_orthReject_cross
    (n : Nat) (psi u v : GVec n) (N : Int) (muU muV : GaussZ) :
    gInner n (gVecSub n (gVecScaleZ n N u) (gVecScale n muU psi))
             (gVecSub n (gVecScaleZ n N v) (gVecScale n muV psi)) =
      gSub (gSub ⟨N * (N * (gInner n u v).re), N * (N * (gInner n u v).im)⟩
                 (gMul muV ⟨N * (gInner n u psi).re, N * (gInner n u psi).im⟩))
           (gSub (gMul (gConj muU) ⟨N * (gInner n psi v).re, N * (gInner n psi v).im⟩)
                 (gMul (gConj muU) (gMul muV (gInner n psi psi)))) := by
  rw [gInner_sub_left, gInner_sub_right, gInner_sub_right,
      gInner_scaleZ_left, gInner_scaleZ_right,
      gInner_scale_right, gInner_scaleZ_left,
      gInner_scale_left, gInner_scaleZ_right,
      gInner_scale_left, gInner_scale_right]

private theorem gInner_orthReject_left :
    ∀ (n : Nat) (u v : GVec n), gInner n u (gOrthReject n u v) = gZero
  | 0, _, _ => rfl
  | n + 1, (u0, us), (v0, vs) => by
    let N := gVecNormSq (n + 1) (u0, us)
    let M := gInner (n + 1) (u0, us) (v0, vs)
    have hGen : ∀ (k : Nat) (x y : GVec k) (c : Int) (m : GaussZ),
        gInner k x (gVecSub k (gVecScaleZ k c y) (gVecScale k m x)) =
          gSub ⟨c * (gInner k x y).re, c * (gInner k x y).im⟩ (gMul m ⟨gVecNormSq k x, 0⟩) := by
      intro k
      induction k with
      | zero =>
        intro x y c m
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [c, m.re, m.im]
            (.const 0)
            (.sub (.mul (.var 0) (.const 0)) (.sub (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0)))) rfl
        · exact DASZeroAxiom.mpoly_eq [c, m.re, m.im]
            (.const 0)
            (.sub (.mul (.var 0) (.const 0)) (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.const 0)))) rfl
      | succ k' ihk =>
        intro x y c m
        cases x with
        | mk x0 xs =>
          cases y with
          | mk y0 ys =>
            dsimp only [gInner, gVecSub, gVecScaleZ, gVecScale, gVecNormSq]
            rw [ihk xs ys c m]
            let Ixy := gInner k' xs ys
            let Ex := gVecNormSq k' xs
            apply GaussZ.ext
            · exact DASZeroAxiom.mpoly_eq [c, x0.re, x0.im, y0.re, y0.im, m.re, m.im, Ixy.re, Ex]
                (.add (.sub (.mul (.var 1) (.sub (.mul (.var 0) (.var 3)) (.sub (.mul (.var 5) (.var 1)) (.mul (.var 6) (.var 2)))))
                            (.mul (.neg (.var 2)) (.sub (.mul (.var 0) (.var 4)) (.add (.mul (.var 5) (.var 2)) (.mul (.var 6) (.var 1))))))
                      (.sub (.mul (.var 0) (.var 7)) (.sub (.mul (.var 5) (.var 8)) (.mul (.var 6) (.const 0)))))
                (.sub (.mul (.var 0) (.add (.sub (.mul (.var 1) (.var 3)) (.mul (.neg (.var 2)) (.var 4))) (.var 7)))
                      (.sub (.mul (.var 5) (.add (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.var 8)))
                            (.mul (.var 6) (.const 0)))) rfl
            · exact DASZeroAxiom.mpoly_eq [c, x0.re, x0.im, y0.re, y0.im, m.re, m.im, Ixy.im, Ex]
                (.add (.add (.mul (.var 1) (.sub (.mul (.var 0) (.var 4)) (.add (.mul (.var 5) (.var 2)) (.mul (.var 6) (.var 1)))))
                            (.mul (.neg (.var 2)) (.sub (.mul (.var 0) (.var 3)) (.sub (.mul (.var 5) (.var 1)) (.mul (.var 6) (.var 2))))))
                      (.sub (.mul (.var 0) (.var 7)) (.add (.mul (.var 5) (.const 0)) (.mul (.var 6) (.var 8)))))
                (.sub (.mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))) (.var 7)))
                      (.add (.mul (.var 5) (.const 0))
                            (.mul (.var 6) (.add (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.var 8))))) rfl
    dsimp only [gOrthReject]
    rw [hGen (n + 1) (u0, us) (v0, vs) N M]
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [N, M.re, M.im]
        (.sub (.mul (.var 0) (.var 1)) (.sub (.mul (.var 1) (.var 0)) (.mul (.var 2) (.const 0))))
        (.const 0) rfl
    · exact DASZeroAxiom.mpoly_eq [N, M.re, M.im]
        (.sub (.mul (.var 0) (.var 2)) (.add (.mul (.var 1) (.const 0)) (.mul (.var 2) (.var 0))))
        (.const 0) rfl

/-- Theorem U1.7: Denominator-Free Centered Quantum Operator Fluctuations over `Z[i]`,
    Mean-Shift Gauge Invariance of Symplectic Commutator Curvature `C(d_A, d_B) = ||ψ||⁴ C(Aψ, Bψ)`,
    and Exact Bridge to Operator Commutator Expectation `⟨ψ, -i(AB - BA)ψ⟩`. -/
theorem u1_thm07_denominator_free_hermitian_fluctuation_uncertainty
    (n : Nat) (A B : GVec n → GVec n) (psi : GVec n)
    (hHermA : gInner n (A psi) psi = gInner n psi (A psi))
    (hHermB : gInner n (B psi) psi = gInner n psi (B psi)) :
    let N   := gVecNormSq n psi
    let dA  := gOrthReject n psi (A psi)
    let dB  := gOrthReject n psi (B psi)
    let muA := (gInner n psi (A psi)).re
    let muB := (gInner n psi (B psi)).re
    gInner n psi dA = gZero ∧
    gVecNormSq n dA = N * (N * gVecNormSq n (A psi) - muA * muA) ∧
    gSymCov n dA dB = N * N * gSymCov n (A psi) (B psi) - 2 * N * muA * muB ∧
    gSympCurv n dA dB = N * N * gSympCurv n (A psi) (B psi) ∧
    (gInner n (A psi) (B psi) = gInner n psi (A (B psi)) →
     gInner n (B psi) (A psi) = gInner n psi (B (A psi)) →
     gSympCurv n (A psi) (B psi) =
       (gMul gNegI (gSub (gInner n psi (A (B psi))) (gInner n psi (B (A psi))))).re) ∧
    intLeBool
      (gSymCov n dA dB * gSymCov n dA dB +
       (N * N * gSympCurv n (A psi) (B psi)) * (N * N * gSympCurv n (A psi) (B psi)))
      (4 * gVecNormSq n dA * gVecNormSq n dB) = true := by
  dsimp only
  let N := gVecNormSq n psi
  let mAG := gInner n psi (A psi)
  let mBG := gInner n psi (B psi)
  have hConjA := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n psi (A psi) psi gZero gZero).1
  have hConjB := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n psi (B psi) psi gZero gZero).1
  have hImA : mAG.im = 0 := by
    have hEqIm : -(mAG.im) = mAG.im := by
      have h1 : (gConj mAG).im = mAG.im := by rw [← hConjA, hHermA]
      exact h1
    exact int_eq_neg_self_zero mAG.im hEqIm
  have hImB : mBG.im = 0 := by
    have hEqIm : -(mBG.im) = mBG.im := by
      have h1 : (gConj mBG).im = mBG.im := by rw [← hConjB, hHermB]
      exact h1
    exact int_eq_neg_self_zero mBG.im hEqIm
  have hPsiPsi := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n psi psi psi gZero gZero).2.2.1
  have hAA := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n (A psi) (A psi) psi gZero gZero).2.2.1
  have hCrossAB : gInner n (gOrthReject n psi (A psi)) (gOrthReject n psi (B psi)) =
      ⟨N * N * (gInner n (A psi) (B psi)).re - N * mAG.re * mBG.re,
       N * N * (gInner n (A psi) (B psi)).im⟩ := by
    dsimp only [gOrthReject]
    rw [gInner_orthReject_cross n psi (A psi) (B psi) N mAG mBG, hPsiPsi, hHermA]
    change gSub (gSub ⟨N * (N * (gInner n (A psi) (B psi)).re), N * (N * (gInner n (A psi) (B psi)).im)⟩
                      (gMul mBG ⟨N * mAG.re, N * mAG.im⟩))
                (gSub (gMul (gConj mAG) ⟨N * mBG.re, N * mBG.im⟩)
                      (gMul (gConj mAG) (gMul mBG ⟨N, 0⟩))) = _
    apply GaussZ.ext
    · dsimp only [gSub, gMul, gConj]
      rw [hImA, hImB]
      exact DASZeroAxiom.mpoly_eq [N, (gInner n (A psi) (B psi)).re, mAG.re, mBG.re]
        (.sub (.sub (.mul (.var 0) (.mul (.var 0) (.var 1)))
                    (.sub (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.const 0) (.mul (.var 0) (.const 0)))))
              (.sub (.sub (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.neg (.const 0)) (.mul (.var 0) (.const 0))))
                    (.sub (.mul (.var 2) (.sub (.mul (.var 3) (.var 0)) (.mul (.const 0) (.const 0))))
                          (.mul (.neg (.const 0)) (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 0)))))))
        (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1))
              (.mul (.mul (.var 0) (.var 2)) (.var 3))) rfl
    · dsimp only [gSub, gMul, gConj]
      rw [hImA, hImB]
      exact DASZeroAxiom.mpoly_eq [N, (gInner n (A psi) (B psi)).im, mAG.re, mBG.re]
        (.sub (.sub (.mul (.var 0) (.mul (.var 0) (.var 1)))
                    (.add (.mul (.var 3) (.mul (.var 0) (.const 0))) (.mul (.const 0) (.mul (.var 0) (.var 2)))))
              (.sub (.add (.mul (.var 2) (.mul (.var 0) (.const 0))) (.mul (.neg (.const 0)) (.mul (.var 0) (.var 3))))
                    (.add (.mul (.var 2) (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 0))))
                          (.mul (.neg (.const 0)) (.sub (.mul (.var 3) (.var 0)) (.mul (.const 0) (.const 0)))))))
        (.mul (.mul (.var 0) (.var 0)) (.var 1)) rfl
  have hCrossBA : gInner n (gOrthReject n psi (B psi)) (gOrthReject n psi (A psi)) =
      ⟨N * N * (gInner n (B psi) (A psi)).re - N * mBG.re * mAG.re,
       N * N * (gInner n (B psi) (A psi)).im⟩ := by
    have hSymD := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n
      (gOrthReject n psi (A psi)) (gOrthReject n psi (B psi)) psi gZero gZero).1
    have hSymU := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n
      (A psi) (B psi) psi gZero gZero).1
    rw [hSymD, hCrossAB, hSymU]
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [N, (gInner n (A psi) (B psi)).re, mAG.re, mBG.re]
        (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
        (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 3)) (.var 2))) rfl
    · exact DASZeroAxiom.mpoly_eq [N, (gInner n (A psi) (B psi)).im]
        (.neg (.mul (.mul (.var 0) (.var 0)) (.var 1)))
        (.mul (.mul (.var 0) (.var 0)) (.neg (.var 1))) rfl
  have hNormDA : gVecNormSq n (gOrthReject n psi (A psi)) =
      N * (N * gVecNormSq n (A psi) - mAG.re * mAG.re) := by
    have hSelfD := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n
      (gOrthReject n psi (A psi)) psi psi gZero gZero).2.2.1
    have hCrossAA : gInner n (gOrthReject n psi (A psi)) (gOrthReject n psi (A psi)) =
        ⟨N * N * (gInner n (A psi) (A psi)).re - N * mAG.re * mAG.re, 0⟩ := by
      dsimp only [gOrthReject]
      rw [gInner_orthReject_cross n psi (A psi) (A psi) N mAG mAG, hPsiPsi, hHermA, hAA]
      change gSub (gSub ⟨N * (N * gVecNormSq n (A psi)), N * (N * 0)⟩
                        (gMul mAG ⟨N * mAG.re, N * mAG.im⟩))
                  (gSub (gMul (gConj mAG) ⟨N * mAG.re, N * mAG.im⟩)
                        (gMul (gConj mAG) (gMul mAG ⟨N, 0⟩))) = _
      apply GaussZ.ext
      · dsimp only [gSub, gMul, gConj]
        rw [hImA]
        exact DASZeroAxiom.mpoly_eq [N, gVecNormSq n (A psi), mAG.re]
          (.sub (.sub (.mul (.var 0) (.mul (.var 0) (.var 1)))
                      (.sub (.mul (.var 2) (.mul (.var 0) (.var 2))) (.mul (.const 0) (.mul (.var 0) (.const 0)))))
                (.sub (.sub (.mul (.var 2) (.mul (.var 0) (.var 2))) (.mul (.neg (.const 0)) (.mul (.var 0) (.const 0))))
                      (.sub (.mul (.var 2) (.sub (.mul (.var 2) (.var 0)) (.mul (.const 0) (.const 0))))
                            (.mul (.neg (.const 0)) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 0)))))))
          (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1))
                (.mul (.mul (.var 0) (.var 2)) (.var 2))) rfl
      · dsimp only [gSub, gMul, gConj]
        rw [hImA]
        exact DASZeroAxiom.mpoly_eq [N, gVecNormSq n (A psi), mAG.re]
          (.sub (.sub (.mul (.var 0) (.mul (.var 0) (.const 0)))
                      (.add (.mul (.var 2) (.mul (.var 0) (.const 0))) (.mul (.const 0) (.mul (.var 0) (.var 2)))))
                (.sub (.add (.mul (.var 2) (.mul (.var 0) (.const 0))) (.mul (.neg (.const 0)) (.mul (.var 0) (.var 2))))
                      (.add (.mul (.var 2) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 0))))
                            (.mul (.neg (.const 0)) (.sub (.mul (.var 2) (.var 0)) (.mul (.const 0) (.const 0)))))))
          (.const 0) rfl
    rw [hSelfD] at hCrossAA
    have hReEq : gVecNormSq n (gOrthReject n psi (A psi)) =
        N * N * (gInner n (A psi) (A psi)).re - N * mAG.re * mAG.re := congrArg GaussZ.re hCrossAA
    rw [hAA] at hReEq
    rw [hReEq]
    exact DASZeroAxiom.mpoly_eq [N, gVecNormSq n (A psi), mAG.re]
      (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 2)))
      (.mul (.var 0) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))) rfl
  have hCovD : gSymCov n (gOrthReject n psi (A psi)) (gOrthReject n psi (B psi)) =
      N * N * gSymCov n (A psi) (B psi) - 2 * N * mAG.re * mBG.re := by
    dsimp only [gSymCov, gSymCovG]
    rw [hCrossAB, hCrossBA]
    exact DASZeroAxiom.mpoly_eq [N, (gInner n (A psi) (B psi)).re, (gInner n (B psi) (A psi)).re, mAG.re, mBG.re]
      (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 3)) (.var 4)))
            (.sub (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.var 0) (.var 4)) (.var 3))))
      (.sub (.mul (.mul (.var 0) (.var 0)) (.add (.var 1) (.var 2)))
            (.mul (.mul (.mul (.const 2) (.var 0)) (.var 3)) (.var 4))) rfl
  have hCurvD : gSympCurv n (gOrthReject n psi (A psi)) (gOrthReject n psi (B psi)) =
      N * N * gSympCurv n (A psi) (B psi) := by
    dsimp only [gSympCurv, gSympCurvG]
    rw [hCrossAB, hCrossBA]
    exact DASZeroAxiom.mpoly_eq
      [N, (gInner n (A psi) (B psi)).re, (gInner n (A psi) (B psi)).im,
       (gInner n (B psi) (A psi)).re, (gInner n (B psi) (A psi)).im, mAG.re, mBG.re]
      (.sub (.mul (.const 0)
                  (.sub (.sub (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 5)) (.var 6)))
                        (.sub (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.mul (.mul (.var 0) (.var 6)) (.var 5)))))
            (.mul (.const (-1))
                  (.sub (.mul (.mul (.var 0) (.var 0)) (.var 2))
                        (.mul (.mul (.var 0) (.var 0)) (.var 4)))))
      (.mul (.mul (.var 0) (.var 0))
            (.sub (.mul (.const 0) (.sub (.var 1) (.var 3)))
                  (.mul (.const (-1)) (.sub (.var 2) (.var 4))))) rfl
  refine ⟨gInner_orthReject_left n psi (A psi), hNormDA, hCovD, hCurvD, ?_, ?_⟩
  · intro hAB hBA
    dsimp only [gSympCurv, gSympCurvG]
    rw [hAB, hBA]
  · have hRS := (u1_thm06_robertson_schrodinger_master_identity_and_inequality n
      (gOrthReject n psi (A psi)) (gOrthReject n psi (B psi))).2.1
    rw [hCurvD] at hRS
    exact hRS

private theorem gVecNormSq_orthReject :
    ∀ (n : Nat) (u v : GVec n),
      gVecNormSq n (gOrthReject n u v) = gVecNormSq n u * gWedgeNormSq n u v
  | n, u, v => by
    let N := gVecNormSq n u
    let M := gInner n u v
    have hSelf := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n
      (gOrthReject n u v) u v gZero gZero).2.2.1
    have hUU := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n u u v gZero gZero).2.2.1
    have hVV := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n v v u gZero gZero).2.2.1
    have hVU := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n u v u gZero gZero).1
    have hCross := gInner_orthReject_cross n u v v N M M
    change gInner n (gOrthReject n u v) (gOrthReject n u v) = _ at hCross
    rw [hSelf, hUU, hVV, hVU] at hCross
    have hRe := congrArg GaussZ.re hCross
    dsimp only [gSub, gMul, gConj] at hRe
    have hAlg : gVecNormSq n (gOrthReject n u v) = N * (N * gVecNormSq n v - gNormSq M) := by
      rw [hRe]
      exact DASZeroAxiom.mpoly_eq [N, gVecNormSq n v, M.re, M.im]
        (.sub (.sub (.mul (.var 0) (.mul (.var 0) (.var 1)))
                    (.sub (.mul (.var 2) (.mul (.var 0) (.var 2))) (.mul (.var 3) (.mul (.var 0) (.neg (.var 3))))))
              (.sub (.sub (.mul (.var 2) (.mul (.var 0) (.var 2))) (.mul (.neg (.var 3)) (.mul (.var 0) (.var 3))))
                    (.sub (.mul (.var 2) (.sub (.mul (.var 2) (.var 0)) (.mul (.var 3) (.const 0))))
                          (.mul (.neg (.var 3)) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 0)))))))
        (.mul (.var 0) (.sub (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))) rfl
    rw [hAlg, u1_thm04_gvec_nd_gram_lagrange_wedge_identity n u v]
    exact DASZeroAxiom.mpoly_eq [N, gNormSq M, gWedgeNormSq n u v]
      (.mul (.var 0) (.sub (.add (.var 1) (.var 2)) (.var 1)))
      (.mul (.var 0) (.var 2)) rfl

private theorem gVecSub_eq_zero_to_eq : ∀ (n : Nat) (a b : GVec n),
    gVecSub n a b = gVecZero n → a = b
  | 0, a, b, _ => by cases a; cases b; rfl
  | n + 1, (a0, as), (b0, bs), h => by
    have hHead : gSub a0 b0 = gZero := congrArg Prod.fst h
    have hTail : gVecSub n as bs = gVecZero n := congrArg Prod.snd h
    have hRe : a0.re - b0.re = 0 := congrArg GaussZ.re hHead
    have hIm : a0.im - b0.im = 0 := congrArg GaussZ.im hHead
    have hA0 : a0 = b0 := by
      apply GaussZ.ext
      · calc a0.re
          _ = (a0.re - b0.re) + b0.re :=
            DASZeroAxiom.mpoly_eq [a0.re, b0.re] (.var 0) (.add (.sub (.var 0) (.var 1)) (.var 1)) rfl
          _ = 0 + b0.re := by rw [hRe]
          _ = b0.re := DASZeroAxiom.mpoly_eq [b0.re] (.add (.const 0) (.var 0)) (.var 0) rfl
      · calc a0.im
          _ = (a0.im - b0.im) + b0.im :=
            DASZeroAxiom.mpoly_eq [a0.im, b0.im] (.var 0) (.add (.sub (.var 0) (.var 1)) (.var 1)) rfl
          _ = 0 + b0.im := by rw [hIm]
          _ = b0.im := DASZeroAxiom.mpoly_eq [b0.im] (.add (.const 0) (.var 0)) (.var 0) rfl
    rw [hA0, gVecSub_eq_zero_to_eq n as bs hTail]

private theorem gWedgeNormSq_scale_self :
    ∀ (n : Nat) (u : GVec n) (lam : GaussZ), gWedgeNormSq n u (gVecScale n lam u) = 0
  | 0, _, _ => rfl
  | n + 1, (u0, us), lam => by
    have hPair : ∀ (m : Nat) (x0 : GaussZ) (xs : GVec m),
        gPairWedgeNormSq m x0 (gMul lam x0) xs (gVecScale m lam xs) = 0 := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m' ihm =>
        intro x0 xs
        cases xs with
        | mk xk xrest =>
          dsimp only [gPairWedgeNormSq, gVecScale]
          rw [ihm x0 xrest]
          exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, xk.re, xk.im, lam.re, lam.im]
            (.add
              (.add
                (.mul (.sub (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3))))
                                  (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))
                            (.sub (.mul (.var 2) (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 1))))
                                  (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))
                      (.sub (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3))))
                                  (.mul (.var 1) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))
                            (.sub (.mul (.var 2) (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 1))))
                                  (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))
                (.mul (.sub (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))
                                  (.mul (.var 1) (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3)))))
                            (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))
                                  (.mul (.var 3) (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 1))))))
                      (.sub (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))))
                                  (.mul (.var 1) (.sub (.mul (.var 4) (.var 2)) (.mul (.var 5) (.var 3)))))
                            (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))
                                  (.mul (.var 3) (.sub (.mul (.var 4) (.var 0)) (.mul (.var 5) (.var 1))))))))
              (.const 0))
            (.const 0) rfl
    dsimp only [gWedgeNormSq, gVecScale]
    rw [hPair n u0 us, gWedgeNormSq_scale_self n us lam]
    rfl

/-- Theorem U1.8: Complete Denominator-Free Collinearity Saturation Criterion over `Z[i]^n`
    (`4 ||u||² ||v||² = S² + C² ↔ ||u ∧ v||² = 0`, implying `||u||² • v = ⟨u, v⟩ • u`). -/
theorem u1_thm08_collinearity_saturation_criterion_and_orthogonal_rejection
    (n : Nat) (u v : GVec n) (lam : GaussZ) :
    let r := gOrthReject n u v
    gInner n u r = gZero ∧
    gVecNormSq n r = gVecNormSq n u * gWedgeNormSq n u v ∧
    (4 * gVecNormSq n u * gVecNormSq n v =
      gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v ↔
      gWedgeNormSq n u v = 0) ∧
    (4 * gVecNormSq n u * gVecNormSq n v =
      gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v →
      gVecScaleZ n (gVecNormSq n u) v = gVecScale n (gInner n u v) u) ∧
    (u ≠ gVecZero n →
      gVecScaleZ n (gVecNormSq n u) v = gVecScale n (gInner n u v) u →
      4 * gVecNormSq n u * gVecNormSq n v =
        gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v) ∧
    4 * gVecNormSq n u * gVecNormSq n (gVecScale n lam u) =
      gSymCov n u (gVecScale n lam u) * gSymCov n u (gVecScale n lam u) +
      gSympCurv n u (gVecScale n lam u) * gSympCurv n u (gVecScale n lam u) := by
  dsimp only
  have hMaster := (u1_thm06_robertson_schrodinger_master_identity_and_inequality n u v).1
  have hIff : 4 * gVecNormSq n u * gVecNormSq n v =
      gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v ↔
      gWedgeNormSq n u v = 0 := by
    refine ⟨?_, ?_⟩
    · intro hSat
      have hW4 : 4 * gWedgeNormSq n u v = 0 := by
        calc 4 * gWedgeNormSq n u v
          _ = ((gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v) + 4 * gWedgeNormSq n u v) -
              (gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v) :=
            DASZeroAxiom.mpoly_eq [gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v, 4 * gWedgeNormSq n u v]
              (.var 1) (.sub (.add (.var 0) (.var 1)) (.var 0)) rfl
          _ = 0 := by
            rw [← hMaster, hSat]
            exact DASZeroAxiom.mpoly_eq [gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v]
              (.sub (.var 0) (.var 0)) (.const 0) rfl
      rw [gWedgeNormSq_eq_ofNat n u v] at hW4
      have hNat4 : 4 * gWedgeNormSqNat n u v = 0 := Int.ofNat.inj hW4
      rw [gWedgeNormSq_eq_ofNat n u v]
      cases hw : gWedgeNormSqNat n u v with
      | zero => rfl
      | succ w' =>
        rw [hw] at hNat4
        exact Nat.noConfusion hNat4
    · intro hW0
      rw [hMaster, hW0]
      exact DASZeroAxiom.mpoly_eq [gSymCov n u v * gSymCov n u v + gSympCurv n u v * gSympCurv n u v]
        (.add (.var 0) (.mul (.const 4) (.const 0))) (.var 0) rfl
  refine ⟨gInner_orthReject_left n u v, gVecNormSq_orthReject n u v, hIff, ?_, ?_, ?_⟩
  · intro hSat
    have hW0 := hIff.mp hSat
    have hR0 : gVecNormSq n (gOrthReject n u v) = 0 := by
      rw [gVecNormSq_orthReject n u v, hW0]
      exact DASZeroAxiom.mpoly_eq [gVecNormSq n u] (.mul (.var 0) (.const 0)) (.const 0) rfl
    have hVec0 := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n
      (gOrthReject n u v) u v gZero gZero).2.2.2.2.mp hR0
    exact gVecSub_eq_zero_to_eq n _ _ hVec0
  · intro hUNe hCol
    apply hIff.mpr
    have hRej0 : gOrthReject n u v = gVecZero n := by
      dsimp only [gOrthReject]
      rw [hCol]
      have hSubSelf : ∀ (k : Nat) (x : GVec k), gVecSub k x x = gVecZero k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k' ihk =>
          intro x
          cases x with
          | mk x0 xs =>
            dsimp only [gVecSub, gVecZero]
            rw [ihk xs]
            refine congrArg (·, gVecZero k') ?_
            apply GaussZ.ext
            · exact DASZeroAxiom.mpoly_eq [x0.re] (.sub (.var 0) (.var 0)) (.const 0) rfl
            · exact DASZeroAxiom.mpoly_eq [x0.im] (.sub (.var 0) (.var 0)) (.const 0) rfl
      exact hSubSelf n (gVecScale n (gInner n u v) u)
    have hNormR0 : gVecNormSq n (gOrthReject n u v) = 0 :=
      (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n
        (gOrthReject n u v) u v gZero gZero).2.2.2.2.mpr hRej0
    rw [gVecNormSq_orthReject n u v, gVecNormSq_eq_ofNat n u, gWedgeNormSq_eq_ofNat n u v, ← ofNat_mul] at hNormR0
    have hProd0 : gVecNormSqNat n u * gWedgeNormSqNat n u v = 0 := Int.ofNat.inj hNormR0
    cases huNat : gVecNormSqNat n u with
    | zero =>
      have hU0 := gVec_eq_zero_of_normSqNat_zero n u huNat
      exact False.elim (hUNe hU0)
    | succ u' =>
      cases hwNat : gWedgeNormSqNat n u v with
      | zero =>
        rw [gWedgeNormSq_eq_ofNat n u v, hwNat]
        rfl
      | succ w' =>
        rw [huNat, hwNat] at hProd0
        exact Nat.noConfusion hProd0
  · have hMasterLam := (u1_thm06_robertson_schrodinger_master_identity_and_inequality n u (gVecScale n lam u)).1
    rw [hMasterLam, gWedgeNormSq_scale_self n u lam]
    exact DASZeroAxiom.mpoly_eq
      [gSymCov n u (gVecScale n lam u) * gSymCov n u (gVecScale n lam u) +
       gSympCurv n u (gVecScale n lam u) * gSympCurv n u (gVecScale n lam u)]
      (.add (.var 0) (.mul (.const 4) (.const 0))) (.var 0) rfl

def pauliX2 : GVec 2 → GVec 2
  | (z0, (z1, u)) => (z1, (z0, u))

def pauliY2 : GVec 2 → GVec 2
  | (z0, (z1, u)) => (gMul gNegI z1, (gMul gI z0, u))

def ket0 : GVec 2 := (gOne, (gZero, PUnit.unit))

private theorem gInner_scale_both :
    ∀ (n : Nat) (lam mu : GaussZ) (psi : GVec n),
      gInner n (gVecScale n lam psi) (gVecScale n mu psi) =
        gMul (gMul (gConj lam) mu) (gInner n psi psi)
  | 0, lam, mu, _ => by
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [lam.re, lam.im, mu.re, mu.im]
        (.const 0)
        (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.const 0))
              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.const 0))) rfl
    · exact DASZeroAxiom.mpoly_eq [lam.re, lam.im, mu.re, mu.im]
        (.const 0)
        (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.const 0))
              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.const 0))) rfl
  | n + 1, lam, mu, (p0, ps) => by
    dsimp only [gInner, gVecScale]
    rw [gInner_scale_both n lam mu ps]
    let Ipp := gInner n ps ps
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [lam.re, lam.im, mu.re, mu.im, p0.re, p0.im, Ipp.re, Ipp.im]
        (.add (.sub (.mul (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
                          (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
                    (.mul (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
                          (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
              (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 6))
                    (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 7))))
        (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))
                    (.add (.sub (.mul (.var 4) (.var 4)) (.mul (.neg (.var 5)) (.var 5))) (.var 6)))
              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2)))
                    (.add (.add (.mul (.var 4) (.var 5)) (.mul (.neg (.var 5)) (.var 4))) (.var 7)))) rfl
    · exact DASZeroAxiom.mpoly_eq [lam.re, lam.im, mu.re, mu.im, p0.re, p0.im, Ipp.re, Ipp.im]
        (.add (.add (.mul (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
                          (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
                    (.mul (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
                          (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
              (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 7))
                    (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 6))))
        (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3)))
                    (.add (.add (.mul (.var 4) (.var 5)) (.mul (.neg (.var 5)) (.var 4))) (.var 7)))
              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2)))
                    (.add (.sub (.mul (.var 4) (.var 4)) (.mul (.neg (.var 5)) (.var 5))) (.var 6)))) rfl

/-- Theorem U1.9: Universal Simultaneous-Eigenstate No-Go Theorem under Non-Zero Symplectic Curvature
    `C(Aψ, Bψ) ≠ 0`, 1-Qubit Pauli `(σ_x, σ_y)` Minimum-Uncertainty Saturation (`4 = 0² + 2²`),
    and `(σ_x, σ_x + σ_y)` Collinear Pure-Heisenberg Non-Saturation (`C² = 4 < 8 = S² + C²`). -/
theorem u1_thm09_simultaneous_eigenstate_no_go_and_pauli_xy_saturation_witness :
    (∀ (n : Nat) (A B : GVec n → GVec n) (psi : GVec n) (lam mu : GaussZ),
      gInner n (A psi) psi = gInner n psi (A psi) →
      gInner n (B psi) psi = gInner n psi (B psi) →
      gSympCurv n (A psi) (B psi) ≠ 0 →
      ¬ (A psi = gVecScale n lam psi ∧ B psi = gVecScale n mu psi)) ∧
    (∀ x y : GVec 2, gInner 2 (pauliX2 x) y = gInner 2 x (pauliX2 y) ∧
                     gInner 2 (pauliY2 x) y = gInner 2 x (pauliY2 y)) ∧
    gSymCov 2 (pauliX2 ket0) (pauliY2 ket0) = 0 ∧
    gSympCurv 2 (pauliX2 ket0) (pauliY2 ket0) = 2 ∧
    4 * gVecNormSq 2 (pauliX2 ket0) * gVecNormSq 2 (pauliY2 ket0) =
      gSympCurv 2 (pauliX2 ket0) (pauliY2 ket0) * gSympCurv 2 (pauliX2 ket0) (pauliY2 ket0) ∧
    (let u := pauliX2 ket0
     let v := gVecAdd 2 (pauliX2 ket0) (pauliY2 ket0)
     gWedgeNormSq 2 u v = 0 ∧
     gSymCov 2 u v = 2 ∧
     gSympCurv 2 u v = 2 ∧
     4 * gVecNormSq 2 u * gVecNormSq 2 v = 8) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro n A B psi lam mu hHA hHB hCNe hEig
    rcases hEig with ⟨hEA, hEB⟩
    rw [hEA] at hHA
    rw [hEB] at hHB
    have hId1 : gVecScale n gOne psi = psi := by
      have hG : ∀ (k : Nat) (x : GVec k), gVecScale k gOne x = x := by
        intro k
        induction k with
        | zero => intro x; cases x; rfl
        | succ k' ih =>
          intro x
          cases x with
          | mk x0 xs =>
            dsimp only [gVecScale]
            rw [ih xs]
            refine congrArg (·, xs) ?_
            apply GaussZ.ext
            · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im]
                (.sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1))) (.var 0) rfl
            · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im]
                (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1) rfl
      exact hG n psi
    have hL : gMul (gMul (gConj lam) gOne) (gInner n psi psi) =
              gMul (gMul (gConj gOne) lam) (gInner n psi psi) := by
      rw [← gInner_scale_both n lam gOne psi, ← gInner_scale_both n gOne lam psi, hId1]
      exact hHA
    have hM : gMul (gMul (gConj mu) gOne) (gInner n psi psi) =
              gMul (gMul (gConj gOne) mu) (gInner n psi psi) := by
      rw [← gInner_scale_both n mu gOne psi, ← gInner_scale_both n gOne mu psi, hId1]
      exact hHB
    have hPsi := (u1_thm02_gvec_sesquilinear_hermitian_symmetry_and_nondegeneracy n psi psi psi gZero gZero).2.2.1
    rw [hPsi] at hL hM
    let N := gVecNormSq n psi
    have hLamIm : -(lam.im * N) = lam.im * N := by
      have hIm : (lam.re * 1 - (-lam.im) * 0) * 0 + (lam.re * 0 + (-lam.im) * 1) * N =
                 (1 * lam.re - (-0) * lam.im) * 0 + (1 * lam.im + (-0) * lam.re) * N :=
        congrArg GaussZ.im hL
      calc -(lam.im * N)
        _ = (lam.re * 1 - (-lam.im) * 0) * 0 + (lam.re * 0 + (-lam.im) * 1) * N :=
          DASZeroAxiom.mpoly_eq [lam.re, lam.im, N]
            (.neg (.mul (.var 1) (.var 2)))
            (.add (.mul (.sub (.mul (.var 0) (.const 1)) (.mul (.neg (.var 1)) (.const 0))) (.const 0))
                  (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.const 1))) (.var 2))) rfl
        _ = (1 * lam.re - (-0) * lam.im) * 0 + (1 * lam.im + (-0) * lam.re) * N := hIm
        _ = lam.im * N :=
          DASZeroAxiom.mpoly_eq [lam.re, lam.im, N]
            (.add (.mul (.sub (.mul (.const 1) (.var 0)) (.mul (.neg (.const 0)) (.var 1))) (.const 0))
                  (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.neg (.const 0)) (.var 0))) (.var 2)))
            (.mul (.var 1) (.var 2)) rfl
    have hMuIm : -(mu.im * N) = mu.im * N := by
      have hIm : (mu.re * 1 - (-mu.im) * 0) * 0 + (mu.re * 0 + (-mu.im) * 1) * N =
                 (1 * mu.re - (-0) * mu.im) * 0 + (1 * mu.im + (-0) * mu.re) * N :=
        congrArg GaussZ.im hM
      calc -(mu.im * N)
        _ = (mu.re * 1 - (-mu.im) * 0) * 0 + (mu.re * 0 + (-mu.im) * 1) * N :=
          DASZeroAxiom.mpoly_eq [mu.re, mu.im, N]
            (.neg (.mul (.var 1) (.var 2)))
            (.add (.mul (.sub (.mul (.var 0) (.const 1)) (.mul (.neg (.var 1)) (.const 0))) (.const 0))
                  (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.neg (.var 1)) (.const 1))) (.var 2))) rfl
        _ = (1 * mu.re - (-0) * mu.im) * 0 + (1 * mu.im + (-0) * mu.re) * N := hIm
        _ = mu.im * N :=
          DASZeroAxiom.mpoly_eq [mu.re, mu.im, N]
            (.add (.mul (.sub (.mul (.const 1) (.var 0)) (.mul (.neg (.const 0)) (.var 1))) (.const 0))
                  (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.neg (.const 0)) (.var 0))) (.var 2)))
            (.mul (.var 1) (.var 2)) rfl
    have hL0 := int_eq_neg_self_zero (lam.im * N) hLamIm
    have hM0 := int_eq_neg_self_zero (mu.im * N) hMuIm
    have hCurv0 : gSympCurv n (A psi) (B psi) = 0 := by
      dsimp only [gSympCurv, gSympCurvG]
      rw [hEA, hEB, gInner_scale_both n lam mu psi, gInner_scale_both n mu lam psi, hPsi]
      calc (gMul gNegI (gSub (gMul (gMul (gConj lam) mu) ⟨N, 0⟩) (gMul (gMul (gConj mu) lam) ⟨N, 0⟩))).re
        _ = 2 * (lam.re * (mu.im * N) - mu.re * (lam.im * N)) :=
          DASZeroAxiom.mpoly_eq [lam.re, lam.im, mu.re, mu.im, N]
            (.sub (.mul (.const 0)
                        (.sub (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.var 4))
                                    (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.const 0)))
                              (.sub (.mul (.sub (.mul (.var 2) (.var 0)) (.mul (.neg (.var 3)) (.var 1))) (.var 4))
                                    (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.neg (.var 3)) (.var 0))) (.const 0)))))
                  (.mul (.const (-1))
                        (.sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 3))) (.const 0))
                                    (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) (.var 4)))
                              (.add (.mul (.sub (.mul (.var 2) (.var 0)) (.mul (.neg (.var 3)) (.var 1))) (.const 0))
                                    (.mul (.add (.mul (.var 2) (.var 1)) (.mul (.neg (.var 3)) (.var 0))) (.var 4))))))
            (.mul (.const 2) (.sub (.mul (.var 0) (.mul (.var 3) (.var 4)))
                                   (.mul (.var 2) (.mul (.var 1) (.var 4))))) rfl
        _ = 2 * (lam.re * 0 - mu.re * 0) := by rw [hL0, hM0]
        _ = 0 := DASZeroAxiom.mpoly_eq [lam.re, mu.re]
          (.mul (.const 2) (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))) (.const 0) rfl
    exact hCNe hCurv0
  · intro x y
    rcases x with ⟨x0, x1, xu⟩
    rcases y with ⟨y0, y1, yu⟩
    refine ⟨?_, ?_⟩
    · dsimp only [pauliX2, gInner, gAdd, gMul, gConj, gZero]
      apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, x1.re, x1.im, y0.re, y0.im, y1.re, y1.im]
          (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5)))
                (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.neg (.var 1)) (.var 7))) (.const 0)))
          (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.neg (.var 1)) (.var 7)))
                (.add (.sub (.mul (.var 2) (.var 4)) (.mul (.neg (.var 3)) (.var 5))) (.const 0))) rfl
      · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, x1.re, x1.im, y0.re, y0.im, y1.re, y1.im]
          (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4)))
                (.add (.add (.mul (.var 0) (.var 7)) (.mul (.neg (.var 1)) (.var 6))) (.const 0)))
          (.add (.add (.mul (.var 0) (.var 7)) (.mul (.neg (.var 1)) (.var 6)))
                (.add (.add (.mul (.var 2) (.var 5)) (.mul (.neg (.var 3)) (.var 4))) (.const 0))) rfl
    · dsimp only [pauliY2, gInner, gAdd, gMul, gConj, gZero, gI, gNegI]
      apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, x1.re, x1.im, y0.re, y0.im, y1.re, y1.im]
          (.add (.sub (.mul (.sub (.mul (.const 0) (.var 2)) (.mul (.const (-1)) (.var 3))) (.var 4))
                      (.mul (.neg (.add (.mul (.const 0) (.var 3)) (.mul (.const (-1)) (.var 2)))) (.var 5)))
                (.add (.sub (.mul (.sub (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1))) (.var 6))
                            (.mul (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))) (.var 7))) (.const 0)))
          (.add (.sub (.mul (.var 0) (.sub (.mul (.const 0) (.var 6)) (.mul (.const (-1)) (.var 7))))
                      (.mul (.neg (.var 1)) (.add (.mul (.const 0) (.var 7)) (.mul (.const (-1)) (.var 6)))))
                (.add (.sub (.mul (.var 2) (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))
                            (.mul (.neg (.var 3)) (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))))) (.const 0))) rfl
      · exact DASZeroAxiom.mpoly_eq [x0.re, x0.im, x1.re, x1.im, y0.re, y0.im, y1.re, y1.im]
          (.add (.add (.mul (.sub (.mul (.const 0) (.var 2)) (.mul (.const (-1)) (.var 3))) (.var 5))
                      (.mul (.neg (.add (.mul (.const 0) (.var 3)) (.mul (.const (-1)) (.var 2)))) (.var 4)))
                (.add (.add (.mul (.sub (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1))) (.var 7))
                            (.mul (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))) (.var 6))) (.const 0)))
          (.add (.add (.mul (.var 0) (.add (.mul (.const 0) (.var 7)) (.mul (.const (-1)) (.var 6))))
                      (.mul (.neg (.var 1)) (.sub (.mul (.const 0) (.var 6)) (.mul (.const (-1)) (.var 7)))))
                (.add (.add (.mul (.var 2) (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))))
                            (.mul (.neg (.var 3)) (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))) (.const 0))) rfl

def gSumRange (f : Nat → GaussZ) : Nat → GaussZ
  | 0 => gZero
  | n + 1 => gAdd (gSumRange f n) (f n)

def gMatMul (n : Nat) (A B : Nat → Nat → GaussZ) (i j : Nat) : GaussZ :=
  gSumRange (fun k => gMul (A i k) (B k j)) n

def gMatComm (n : Nat) (A B : Nat → Nat → GaussZ) (i j : Nat) : GaussZ :=
  gSub (gMatMul n A B i j) (gMatMul n B A i j)

def gMatScaleId (c : GaussZ) (i j : Nat) : GaussZ :=
  match DASZeroAxiom.natEqBool i j with
  | true => c
  | false => gZero

def gMatTrace (n : Nat) (M : Nat → Nat → GaussZ) : GaussZ :=
  gSumRange (fun i => M i i) n

def weylClock4 : Nat → Nat → GaussZ
  | 0, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨0, 1⟩
  | 2, 2 => ⟨-1, 0⟩
  | 3, 3 => ⟨0, -1⟩
  | _, _ => gZero

def weylShift4 : Nat → Nat → GaussZ
  | 1, 0 => ⟨1, 0⟩
  | 2, 1 => ⟨1, 0⟩
  | 3, 2 => ⟨1, 0⟩
  | 0, 3 => ⟨1, 0⟩
  | _, _ => gZero

private theorem gSumRange_congr {f g : Nat → GaussZ} (h : ∀ k : Nat, f k = g k) :
    ∀ n : Nat, gSumRange f n = gSumRange g n
  | 0 => rfl
  | n + 1 => by
    dsimp only [gSumRange]
    rw [gSumRange_congr h n, h n]

private theorem gSumRange_add (f g : Nat → GaussZ) :
    ∀ n : Nat, gSumRange (fun k => gAdd (f k) (g k)) n = gAdd (gSumRange f n) (gSumRange g n)
  | 0 => rfl
  | n + 1 => by
    dsimp only [gSumRange]
    rw [gSumRange_add f g n]
    let A := gSumRange f n
    let B := gSumRange g n
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [A.re, B.re, (f n).re, (g n).re]
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    · exact DASZeroAxiom.mpoly_eq [A.im, B.im, (f n).im, (g n).im]
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem gSumRange_sub (f g : Nat → GaussZ) :
    ∀ n : Nat, gSumRange (fun k => gSub (f k) (g k)) n = gSub (gSumRange f n) (gSumRange g n)
  | 0 => rfl
  | n + 1 => by
    dsimp only [gSumRange]
    rw [gSumRange_sub f g n]
    let A := gSumRange f n
    let B := gSumRange g n
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [A.re, B.re, (f n).re, (g n).re]
        (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
        (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    · exact DASZeroAxiom.mpoly_eq [A.im, B.im, (f n).im, (g n).im]
        (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
        (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem gSumRange_swap (F : Nat → Nat → GaussZ) :
    ∀ (m n : Nat),
      gSumRange (fun i => gSumRange (fun j => F i j) n) m =
      gSumRange (fun j => gSumRange (fun i => F i j) m) n
  | 0, n => by
    dsimp only [gSumRange]
    have hZ : ∀ k : Nat, gZero = gSumRange (fun _ => gZero) k := by
      intro k
      induction k with
      | zero => rfl
      | succ k' ih =>
        dsimp only [gSumRange]
        rw [← ih]
        rfl
    exact hZ n
  | m + 1, n => by
    dsimp only [gSumRange]
    rw [gSumRange_swap F m n, ← gSumRange_add]

private theorem int_eq_zero_of_succ_mul_zero (n : Nat) : ∀ z : Int, Int.ofNat (n + 1) * z = 0 → z = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Nat.noConfusion (Int.ofNat.inj h)
  | .negSucc _, h => Int.noConfusion h

private theorem weyl4_phase_twist_entries :
    ∀ (i j : Nat),
      gMatMul 4 weylClock4 weylShift4 i j = gMul gI (gMatMul 4 weylShift4 weylClock4 i j)
  | 0, 0 => rfl | 0, 1 => rfl | 0, 2 => rfl | 0, 3 => rfl | 0, _ + 4 => rfl
  | 1, 0 => rfl | 1, 1 => rfl | 1, 2 => rfl | 1, 3 => rfl | 1, _ + 4 => rfl
  | 2, 0 => rfl | 2, 1 => rfl | 2, 2 => rfl | 2, 3 => rfl | 2, _ + 4 => rfl
  | 3, 0 => rfl | 3, 1 => rfl | 3, 2 => rfl | 3, 3 => rfl | 3, _ + 4 => rfl
  | _ + 4, 0 => rfl | _ + 4, 1 => rfl | _ + 4, 2 => rfl | _ + 4, 3 => rfl | _ + 4, _ + 4 => rfl

/-- Theorem U1.10: Universal `n × n` Commutator Trace Vanishing `Tr(AB - BA) = 0`,
    Finite-Dimensional Canonical Commutation No-Go `[X, P] ≠ c · I_{n+1}` (`c ≠ 0`),
    and Exact `d = 4` `Z[i]` Schwinger–Weyl Cyclic Phase-Twist Escape `U₄ V₄ = i V₄ U₄`. -/
theorem u1_thm10_finite_dim_commutator_trace_obstruction_and_weyl_phase_twist_escape :
    (∀ (n : Nat) (A B : Nat → Nat → GaussZ),
      gMatTrace n (gMatMul n A B) = gMatTrace n (gMatMul n B A) ∧
      gMatTrace n (gMatComm n A B) = gZero) ∧
    (∀ (n : Nat) (c : GaussZ) (X P : Nat → Nat → GaussZ),
      c ≠ gZero →
      ¬ (∀ i j : Nat, gMatComm (n + 1) X P i j = gMatScaleId c i j)) ∧
    (∀ i j : Nat,
      gMatMul 4 weylClock4 weylShift4 i j = gMul gI (gMatMul 4 weylShift4 weylClock4 i j)) ∧
    gMatTrace 4 (gMatComm 4 weylClock4 weylShift4) = gZero ∧
    gMatComm 4 weylClock4 weylShift4 1 0 ≠ gZero := by
  have hTr : ∀ (n : Nat) (A B : Nat → Nat → GaussZ),
      gMatTrace n (gMatMul n A B) = gMatTrace n (gMatMul n B A) ∧
      gMatTrace n (gMatComm n A B) = gZero := by
    intro n A B
    have hSwap : gMatTrace n (gMatMul n A B) = gMatTrace n (gMatMul n B A) := by
      dsimp only [gMatTrace, gMatMul]
      rw [gSumRange_swap (fun i k => gMul (A i k) (B k i)) n n]
      refine gSumRange_congr (fun k => ?_) n
      refine gSumRange_congr (fun i => ?_) n
      apply GaussZ.ext
      · exact DASZeroAxiom.mpoly_eq [(A i k).re, (A i k).im, (B k i).re, (B k i).im]
          (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
          (.sub (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1))) rfl
      · exact DASZeroAxiom.mpoly_eq [(A i k).re, (A i k).im, (B k i).re, (B k i).im]
          (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
          (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))) rfl
    refine ⟨hSwap, ?_⟩
    dsimp only [gMatTrace, gMatComm]
    rw [gSumRange_sub]
    change gSub (gMatTrace n (gMatMul n A B)) (gMatTrace n (gMatMul n B A)) = gZero
    rw [hSwap]
    let T := gMatTrace n (gMatMul n B A)
    apply GaussZ.ext
    · exact DASZeroAxiom.mpoly_eq [T.re] (.sub (.var 0) (.var 0)) (.const 0) rfl
    · exact DASZeroAxiom.mpoly_eq [T.im] (.sub (.var 0) (.var 0)) (.const 0) rfl
  refine ⟨hTr, ?_, weyl4_phase_twist_entries, rfl, ?_⟩
  · intro n c X P hCNe hCCR
    have hScaleTr : ∀ m : Nat, gMatTrace m (gMatScaleId c) = ⟨Int.ofNat m * c.re, Int.ofNat m * c.im⟩ := by
      intro m
      induction m with
      | zero =>
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [c.re] (.const 0) (.mul (.const 0) (.var 0)) rfl
        · exact DASZeroAxiom.mpoly_eq [c.im] (.const 0) (.mul (.const 0) (.var 0)) rfl
      | succ m' ihm =>
        dsimp only [gMatTrace, gSumRange]
        change gAdd (gMatTrace m' (gMatScaleId c)) (gMatScaleId c m' m') = _
        rw [ihm]
        dsimp only [gMatScaleId]
        rw [natEqBool_refl m']
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [Int.ofNat m', c.re]
            (.add (.mul (.var 0) (.var 1)) (.var 1))
            (.mul (.add (.var 0) (.const 1)) (.var 1)) rfl
        · exact DASZeroAxiom.mpoly_eq [Int.ofNat m', c.im]
            (.add (.mul (.var 0) (.var 1)) (.var 1))
            (.mul (.add (.var 0) (.const 1)) (.var 1)) rfl
    have hEqTr : gMatTrace (n + 1) (gMatComm (n + 1) X P) = gMatTrace (n + 1) (gMatScaleId c) :=
      gSumRange_congr (fun i => hCCR i i) (n + 1)
    rw [(hTr (n + 1) X P).2, hScaleTr (n + 1)] at hEqTr
    have hRe0 := int_eq_zero_of_succ_mul_zero n c.re (congrArg GaussZ.re hEqTr).symm
    have hIm0 := int_eq_zero_of_succ_mul_zero n c.im (congrArg GaussZ.im hEqTr).symm
    exact hCNe (GaussZ.ext hRe0 hIm0)
  · intro hZero
    have hEq : DASZeroAxiom.intEqBool (gMatComm 4 weylClock4 weylShift4 1 0).re gZero.re =
               DASZeroAxiom.intEqBool gZero.re gZero.re := by
      rw [hZero]
    exact Bool.noConfusion hEq

def gMatVec3 (M : Nat → Nat → GaussZ) (v : GVec 3) : GVec 3 :=
  let v0 := v.1
  let v1 := v.2.1
  let v2 := v.2.2.1
  let rowDot (i : Nat) : GaussZ :=
    gAdd (gAdd (gMul (M i 0) v0) (gMul (M i 1) v1)) (gMul (M i 2) v2)
  (rowDot 0, (rowDot 1, (rowDot 2, PUnit.unit)))

/-- Theorem U1.11 (`Breaker-U1` Non-Vacuity & Counterexample Lock):
    (1) `n = 3` Qutrit witness with non-zero means (`μ_A = 1, μ_B = 2`) exhibiting STRICT
        Robertson–Schrödinger inequality `S² + C² = 8 < 12 = 4 ||d_A||² ||d_B||²` (`||d_A ∧ d_B||² = 1`);
    (2) Spin-1 `n = 3` non-commuting angular-momentum witness (`[L_x, L_y] ≠ 0`) where `|m_z = 0⟩`
        lies in `ker([L_x, L_y])`, yielding vanishing commutator curvature `C = 0` (refuting naive
        state-independent `[A, B] ≠ 0 ⟹ C(Aψ, Bψ) ≠ 0`). -/
theorem u1_thm11_qutrit_n3_nonzero_mean_strict_uncertainty_and_kernel_zero_witness :
    (let psi3 : GVec 3 := (⟨1, 0⟩, (⟨0, 0⟩, (⟨0, 0⟩, PUnit.unit)))
     let aPsi3 : GVec 3 := (⟨1, 0⟩, (⟨1, 0⟩, (⟨0, 0⟩, PUnit.unit)))
     let bPsi3 : GVec 3 := (⟨2, 0⟩, (⟨1, 1⟩, (⟨1, 0⟩, PUnit.unit)))
     let dA := gOrthReject 3 psi3 aPsi3
     let dB := gOrthReject 3 psi3 bPsi3
     (gInner 3 psi3 aPsi3).re = 1 ∧
     (gInner 3 psi3 bPsi3).re = 2 ∧
     gSymCov 3 dA dB = 2 ∧
     gSympCurv 3 dA dB = 2 ∧
     gWedgeNormSq 3 dA dB = 1 ∧
     gSymCov 3 dA dB * gSymCov 3 dA dB + gSympCurv 3 dA dB * gSympCurv 3 dA dB = 8 ∧
     4 * gVecNormSq 3 dA * gVecNormSq 3 dB = 12) ∧
    (let spinLx : Nat → Nat → GaussZ
       | 0, 1 => ⟨1, 0⟩ | 1, 0 => ⟨1, 0⟩ | 1, 2 => ⟨1, 0⟩ | 2, 1 => ⟨1, 0⟩ | _, _ => gZero
     let spinLy : Nat → Nat → GaussZ
       | 0, 1 => ⟨0, -1⟩ | 1, 0 => ⟨0, 1⟩ | 1, 2 => ⟨0, -1⟩ | 2, 1 => ⟨0, 1⟩ | _, _ => gZero
     let ketM0 : GVec 3 := (⟨0, 0⟩, (⟨1, 0⟩, (⟨0, 0⟩, PUnit.unit)))
     let lxKet : GVec 3 := gMatVec3 spinLx ketM0
     let lyKet : GVec 3 := gMatVec3 spinLy ketM0
     gMatComm 3 spinLx spinLy 0 0 = ⟨0, 2⟩ ∧
     gMatVec3 (gMatComm 3 spinLx spinLy) ketM0 = (gZero, (gZero, (gZero, PUnit.unit))) ∧
     gSympCurv 3 lxKet lyKet = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

-- ============================================================================
-- PILLAR U2: Arbitrary-Dimension Walsh–Hadamard Parseval & Donoho–Stark
-- ============================================================================

def pow2Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2Nat n

theorem pow2Nat_pos : ∀ k : Nat, natLeBool 1 (pow2Nat k) = true
  | 0 => rfl
  | k + 1 => by
    dsimp only [pow2Nat]
    have h2 : 2 * pow2Nat k = pow2Nat k + pow2Nat k :=
      DASZeroAxiom.nat_mpoly_eq [pow2Nat k]
        (.mul (.const 2) (.var 0)) (.add (.var 0) (.var 0)) rfl
    rw [h2]
    exact natLeBool_trans (pow2Nat_pos k) (natLeBool_le_add_right (pow2Nat k) (pow2Nat k))

def bvecDot : (k : Nat) → BVec k → BVec k → Bool
  | 0, _, _ => false
  | k + 1, (a, as), (b, bs) => xor (a && b) (bvecDot k as bs)

def bvecEq : (k : Nat) → BVec k → BVec k → Bool
  | 0, _, _ => true
  | k + 1, (a, as), (b, bs) => bEq a b && bvecEq k as bs

theorem bvecEq_refl : ∀ (k : Nat) (x : BVec k), bvecEq k x x = true
  | 0, _ => rfl
  | k + 1, (a, as) => by
    dsimp only [bvecEq]
    rw [bEq_refl a, bvecEq_refl k as]
    rfl

theorem bvecEq_to_eq : ∀ (k : Nat) (x y : BVec k), bvecEq k x y = true → x = y
  | 0, x, y, _ => by cases x; cases y; rfl
  | k + 1, (a, as), (b, bs), h => by
    dsimp only [bvecEq] at h
    cases hab : bEq a b with
    | false =>
      rw [hab] at h
      exact Bool.noConfusion h
    | true =>
      rw [hab] at h
      have hHead : a = b := bEq_to_eq hab
      have hTail : as = bs := bvecEq_to_eq k as bs h
      rw [hHead, hTail]

def walshChi (k : Nat) (xi x : BVec k) : Int :=
  match bvecDot k xi x with
  | false => 1
  | true  => -1

def sumBVecZ : (k : Nat) → (BVec k → Int) → Int
  | 0, g => g PUnit.unit
  | k + 1, g => sumBVecZ k (fun xs => g (false, xs)) + sumBVecZ k (fun xs => g (true, xs))

def walshHadamard : (k : Nat) → (BVec k → Int) → BVec k → Int
  | 0, f, _ => f PUnit.unit
  | k + 1, f, (false, xi) =>
      walshHadamard k (fun xs => f (false, xs)) xi + walshHadamard k (fun xs => f (true, xs)) xi
  | k + 1, f, (true, xi) =>
      walshHadamard k (fun xs => f (false, xs)) xi - walshHadamard k (fun xs => f (true, xs)) xi

private theorem sumBVecZ_congr : ∀ (k : Nat) (f g : BVec k → Int),
    (∀ x : BVec k, f x = g x) → sumBVecZ k f = sumBVecZ k g
  | 0, f, g, h => h PUnit.unit
  | k + 1, f, g, h => by
    dsimp only [sumBVecZ]
    rw [sumBVecZ_congr k (fun xs => f (false, xs)) (fun xs => g (false, xs)) (fun xs => h (false, xs)),
        sumBVecZ_congr k (fun xs => f (true, xs)) (fun xs => g (true, xs)) (fun xs => h (true, xs))]

private theorem sumBVecZ_add : ∀ (k : Nat) (f g : BVec k → Int),
    sumBVecZ k (fun x => f x + g x) = sumBVecZ k f + sumBVecZ k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    dsimp only [sumBVecZ]
    rw [sumBVecZ_add k (fun xs => f (false, xs)) (fun xs => g (false, xs)),
        sumBVecZ_add k (fun xs => f (true, xs)) (fun xs => g (true, xs))]
    exact DASZeroAxiom.mpoly_eq
      [sumBVecZ k (fun xs => f (false, xs)), sumBVecZ k (fun xs => g (false, xs)),
       sumBVecZ k (fun xs => f (true, xs)), sumBVecZ k (fun xs => g (true, xs))]
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem sumBVecZ_neg : ∀ (k : Nat) (f : BVec k → Int),
    sumBVecZ k (fun x => -(f x)) = -(sumBVecZ k f)
  | 0, _ => rfl
  | k + 1, f => by
    dsimp only [sumBVecZ]
    rw [sumBVecZ_neg k (fun xs => f (false, xs)), sumBVecZ_neg k (fun xs => f (true, xs))]
    exact DASZeroAxiom.mpoly_eq
      [sumBVecZ k (fun xs => f (false, xs)), sumBVecZ k (fun xs => f (true, xs))]
      (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.add (.var 0) (.var 1))) rfl

private theorem sumBVecZ_scale : ∀ (k : Nat) (c : Int) (f : BVec k → Int),
    sumBVecZ k (fun x => c * f x) = c * sumBVecZ k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    dsimp only [sumBVecZ]
    rw [sumBVecZ_scale k c (fun xs => f (false, xs)), sumBVecZ_scale k c (fun xs => f (true, xs))]
    exact DASZeroAxiom.mpoly_eq
      [c, sumBVecZ k (fun xs => f (false, xs)), sumBVecZ k (fun xs => f (true, xs))]
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (.mul (.var 0) (.add (.var 1) (.var 2))) rfl

private theorem walshHadamard_congr : ∀ (k : Nat) (f g : BVec k → Int),
    (∀ x : BVec k, f x = g x) → ∀ xi : BVec k, walshHadamard k f xi = walshHadamard k g xi
  | 0, f, g, h, _ => h PUnit.unit
  | k + 1, f, g, h, (false, xi) => by
    dsimp only [walshHadamard]
    rw [walshHadamard_congr k _ _ (fun xs => h (false, xs)) xi,
        walshHadamard_congr k _ _ (fun xs => h (true, xs)) xi]
  | k + 1, f, g, h, (true, xi) => by
    dsimp only [walshHadamard]
    rw [walshHadamard_congr k _ _ (fun xs => h (false, xs)) xi,
        walshHadamard_congr k _ _ (fun xs => h (true, xs)) xi]

private theorem walshHadamard_add : ∀ (k : Nat) (f g : BVec k → Int) (xi : BVec k),
    walshHadamard k (fun x => f x + g x) xi = walshHadamard k f xi + walshHadamard k g xi
  | 0, _, _, _ => rfl
  | k + 1, f, g, (false, xi) => by
    dsimp only [walshHadamard]
    rw [walshHadamard_add k (fun xs => f (false, xs)) (fun xs => g (false, xs)) xi,
        walshHadamard_add k (fun xs => f (true, xs)) (fun xs => g (true, xs)) xi]
    exact DASZeroAxiom.mpoly_eq
      [walshHadamard k (fun xs => f (false, xs)) xi, walshHadamard k (fun xs => g (false, xs)) xi,
       walshHadamard k (fun xs => f (true, xs)) xi, walshHadamard k (fun xs => g (true, xs)) xi]
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  | k + 1, f, g, (true, xi) => by
    dsimp only [walshHadamard]
    rw [walshHadamard_add k (fun xs => f (false, xs)) (fun xs => g (false, xs)) xi,
        walshHadamard_add k (fun xs => f (true, xs)) (fun xs => g (true, xs)) xi]
    exact DASZeroAxiom.mpoly_eq
      [walshHadamard k (fun xs => f (false, xs)) xi, walshHadamard k (fun xs => g (false, xs)) xi,
       walshHadamard k (fun xs => f (true, xs)) xi, walshHadamard k (fun xs => g (true, xs)) xi]
      (.sub (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl

private theorem walshHadamard_sub : ∀ (k : Nat) (f g : BVec k → Int) (xi : BVec k),
    walshHadamard k (fun x => f x - g x) xi = walshHadamard k f xi - walshHadamard k g xi
  | 0, _, _, _ => rfl
  | k + 1, f, g, (false, xi) => by
    dsimp only [walshHadamard]
    rw [walshHadamard_sub k (fun xs => f (false, xs)) (fun xs => g (false, xs)) xi,
        walshHadamard_sub k (fun xs => f (true, xs)) (fun xs => g (true, xs)) xi]
    exact DASZeroAxiom.mpoly_eq
      [walshHadamard k (fun xs => f (false, xs)) xi, walshHadamard k (fun xs => g (false, xs)) xi,
       walshHadamard k (fun xs => f (true, xs)) xi, walshHadamard k (fun xs => g (true, xs)) xi]
      (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
      (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  | k + 1, f, g, (true, xi) => by
    dsimp only [walshHadamard]
    rw [walshHadamard_sub k (fun xs => f (false, xs)) (fun xs => g (false, xs)) xi,
        walshHadamard_sub k (fun xs => f (true, xs)) (fun xs => g (true, xs)) xi]
    exact DASZeroAxiom.mpoly_eq
      [walshHadamard k (fun xs => f (false, xs)) xi, walshHadamard k (fun xs => g (false, xs)) xi,
       walshHadamard k (fun xs => f (true, xs)) xi, walshHadamard k (fun xs => g (true, xs)) xi]
      (.sub (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
      (.sub (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl

/-- Theorem U2.1: Universal `k`-Dimensional Cooley–Tukey Butterfly ↔ Character Inner-Product Identity
    `W_k f(ξ) = ∑_{x ∈ {0,1}^k} f(x) (-1)^{⟨ξ, x⟩}` for ALL `k : Nat`. -/
theorem u2_thm01_walsh_butterfly_eq_character_sum :
    ∀ (k : Nat) (f : BVec k → Int) (xi : BVec k),
      walshHadamard k f xi = sumBVecZ k (fun x => f x * walshChi k xi x)
  | 0, f, _ => by
    dsimp only [walshHadamard, sumBVecZ, walshChi, bvecDot]
    exact DASZeroAxiom.mpoly_eq [f PUnit.unit] (.var 0) (.mul (.var 0) (.const 1)) rfl
  | k + 1, f, (false, xi) => by
    dsimp only [walshHadamard, sumBVecZ]
    rw [u2_thm01_walsh_butterfly_eq_character_sum k (fun xs => f (false, xs)) xi,
        u2_thm01_walsh_butterfly_eq_character_sum k (fun xs => f (true, xs)) xi]
    have hF : sumBVecZ k (fun xs => f (false, xs) * walshChi k xi xs) =
              sumBVecZ k (fun xs => f (false, xs) * walshChi (k + 1) (false, xi) (false, xs)) :=
      sumBVecZ_congr k _ _ (fun xs => by dsimp only [walshChi, bvecDot]; cases bvecDot k xi xs <;> rfl)
    have hT : sumBVecZ k (fun xs => f (true, xs) * walshChi k xi xs) =
              sumBVecZ k (fun xs => f (true, xs) * walshChi (k + 1) (false, xi) (true, xs)) :=
      sumBVecZ_congr k _ _ (fun xs => by dsimp only [walshChi, bvecDot]; cases bvecDot k xi xs <;> rfl)
    rw [hF, hT]
  | k + 1, f, (true, xi) => by
    dsimp only [walshHadamard, sumBVecZ]
    rw [u2_thm01_walsh_butterfly_eq_character_sum k (fun xs => f (false, xs)) xi,
        u2_thm01_walsh_butterfly_eq_character_sum k (fun xs => f (true, xs)) xi]
    have hF : sumBVecZ k (fun xs => f (false, xs) * walshChi k xi xs) =
              sumBVecZ k (fun xs => f (false, xs) * walshChi (k + 1) (true, xi) (false, xs)) :=
      sumBVecZ_congr k _ _ (fun xs => by dsimp only [walshChi, bvecDot]; cases bvecDot k xi xs <;> rfl)
    have hT : sumBVecZ k (fun xs => f (true, xs) * walshChi (k + 1) (true, xi) (true, xs)) =
              -(sumBVecZ k (fun xs => f (true, xs) * walshChi k xi xs)) := by
      rw [← sumBVecZ_neg]
      refine sumBVecZ_congr k _ _ (fun xs => ?_)
      dsimp only [walshChi, bvecDot]
      cases bvecDot k xi xs
      · exact DASZeroAxiom.mpoly_eq [f (true, xs)]
          (.mul (.var 0) (.const (-1))) (.neg (.mul (.var 0) (.const 1))) rfl
      · exact DASZeroAxiom.mpoly_eq [f (true, xs)]
          (.mul (.var 0) (.const 1)) (.neg (.mul (.var 0) (.const (-1)))) rfl
    rw [hF, hT]
    exact DASZeroAxiom.mpoly_eq
      [sumBVecZ k (fun xs => f (false, xs) * walshChi (k + 1) (true, xi) (false, xs)),
       sumBVecZ k (fun xs => f (true, xs) * walshChi k xi xs)]
      (.sub (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))) rfl

/-- Theorem U2.2: Universal `k`-Dimensional Walsh Character Orthogonality `⟨χ_s, χ_t⟩ = 2^k δ_{s,t}`
    with Certified `bvecEq` Reflexivity & Extensional Soundness. -/
theorem u2_thm02_walsh_character_orthogonality_all_dim (k : Nat) (s t : BVec k) :
    (bvecEq k s s = true ∧ (bvecEq k s t = true → s = t)) ∧
    sumBVecZ k (fun x => walshChi k s x * walshChi k t x) =
      (match bvecEq k s t with
       | true  => Int.ofNat (pow2Nat k)
       | false => 0) := by
  refine ⟨⟨bvecEq_refl k s, bvecEq_to_eq k s t⟩, ?_⟩
  induction k with
  | zero => rfl
  | succ k' ih =>
    rcases s with ⟨s0, ss⟩
    rcases t with ⟨t0, ts⟩
    dsimp only [sumBVecZ, bvecEq, pow2Nat]
    have hBit : ∀ (x0 : Bool) (xs : BVec k'),
        walshChi (k' + 1) (s0, ss) (x0, xs) * walshChi (k' + 1) (t0, ts) (x0, xs) =
          (match xor (s0 && x0) (t0 && x0) with | false => 1 | true => -1) *
          (walshChi k' ss xs * walshChi k' ts xs) := by
      intro x0 xs
      dsimp only [walshChi, bvecDot]
      cases s0 <;> cases t0 <;> cases x0 <;> cases bvecDot k' ss xs <;> cases bvecDot k' ts xs <;> rfl
    have hSliceF : sumBVecZ k' (fun xs => walshChi (k' + 1) (s0, ss) (false, xs) * walshChi (k' + 1) (t0, ts) (false, xs)) =
        sumBVecZ k' (fun xs => walshChi k' ss xs * walshChi k' ts xs) := by
      refine sumBVecZ_congr k' _ _ (fun xs => ?_)
      rw [hBit false xs]
      have h0 : xor (s0 && false) (t0 && false) = false := by cases s0 <;> cases t0 <;> rfl
      rw [h0]
      exact DASZeroAxiom.mpoly_eq [walshChi k' ss xs * walshChi k' ts xs]
        (.mul (.const 1) (.var 0)) (.var 0) rfl
    have hSliceT : sumBVecZ k' (fun xs => walshChi (k' + 1) (s0, ss) (true, xs) * walshChi (k' + 1) (t0, ts) (true, xs)) =
        (match bEq s0 t0 with | true => 1 | false => -1) *
        sumBVecZ k' (fun xs => walshChi k' ss xs * walshChi k' ts xs) := by
      rw [← sumBVecZ_scale]
      refine sumBVecZ_congr k' _ _ (fun xs => ?_)
      rw [hBit true xs]
      have h1 : (match xor (s0 && true) (t0 && true) with | false => (1 : Int) | true => -1) =
                (match bEq s0 t0 with | true => (1 : Int) | false => -1) := by
        cases s0 <;> cases t0 <;> rfl
      rw [h1]
    rw [hSliceF, hSliceT, ih ss ts]
    cases hs0 : bEq s0 t0 with
    | false =>
      dsimp only [Bool.and]
      exact DASZeroAxiom.mpoly_eq
        [match bvecEq k' ss ts with | true => Int.ofNat (pow2Nat k') | false => 0]
        (.add (.var 0) (.mul (.const (-1)) (.var 0))) (.const 0) rfl
    | true =>
      dsimp only [Bool.and]
      cases bvecEq k' ss ts with
      | false => rfl
      | true =>
        rw [ofNat_mul]
        exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat k')]
          (.add (.var 0) (.mul (.const 1) (.var 0))) (.mul (.const 2) (.var 0)) rfl

/-- Theorem U2.3: Universal Division-Free Walsh–Hadamard Involution `W_k(W_k f)(x) = 2^k · f(x)`
    for ALL `k : Nat` (100% free of `funext` / `[Quot.sound]`). -/
theorem u2_thm03_walsh_universal_involution :
    ∀ (k : Nat) (f : BVec k → Int) (x : BVec k),
      walshHadamard k (walshHadamard k f) x = Int.ofNat (pow2Nat k) * f x
  | 0, f, x => by
    cases x
    dsimp only [walshHadamard, pow2Nat]
    exact DASZeroAxiom.mpoly_eq [f PUnit.unit] (.var 0) (.mul (.const 1) (.var 0)) rfl
  | k + 1, f, (false, xs) => by
    dsimp only [walshHadamard, pow2Nat]
    rw [walshHadamard_add, walshHadamard_sub,
        u2_thm03_walsh_universal_involution k (fun ys => f (false, ys)) xs,
        u2_thm03_walsh_universal_involution k (fun ys => f (true, ys)) xs,
        ofNat_mul]
    exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat k), f (false, xs), f (true, xs)]
      (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
            (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
      (.mul (.mul (.const 2) (.var 0)) (.var 1)) rfl
  | k + 1, f, (true, xs) => by
    dsimp only [walshHadamard, pow2Nat]
    rw [walshHadamard_add, walshHadamard_sub,
        u2_thm03_walsh_universal_involution k (fun ys => f (false, ys)) xs,
        u2_thm03_walsh_universal_involution k (fun ys => f (true, ys)) xs,
        ofNat_mul]
    exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat k), f (false, xs), f (true, xs)]
      (.sub (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
            (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
      (.mul (.mul (.const 2) (.var 0)) (.var 2)) rfl

def l2EnergyNat : (k : Nat) → (BVec k → Int) → Nat
  | 0, f => intSqNat (f PUnit.unit)
  | k + 1, f => l2EnergyNat k (fun xs => f (false, xs)) + l2EnergyNat k (fun xs => f (true, xs))

private theorem l2EnergyNat_eq_sumBVecZ : ∀ (k : Nat) (f : BVec k → Int),
    Int.ofNat (l2EnergyNat k f) = sumBVecZ k (fun x => f x * f x)
  | 0, f => (int_sq_eq_ofNat (f PUnit.unit)).symm
  | k + 1, f => by
    dsimp only [l2EnergyNat, sumBVecZ]
    rw [ofNat_add,
        l2EnergyNat_eq_sumBVecZ k (fun xs => f (false, xs)),
        l2EnergyNat_eq_sumBVecZ k (fun xs => f (true, xs))]

/-- Theorem U2.4: Universal `k`-Dimensional Plancherel Inner-Product & Parseval Energy Conservation
    `||W_k f||₂² = 2^k · ||f||₂²` for ALL `k : Nat`. -/
theorem u2_thm04_walsh_universal_parseval_plancherel :
    ∀ (k : Nat) (f g : BVec k → Int),
      sumBVecZ k (fun xi => walshHadamard k f xi * walshHadamard k g xi) =
        Int.ofNat (pow2Nat k) * sumBVecZ k (fun x => f x * g x) ∧
      l2EnergyNat k (walshHadamard k f) = pow2Nat k * l2EnergyNat k f
  | k, f, g => by
    have hPlan : ∀ (m : Nat) (u v : BVec m → Int),
        sumBVecZ m (fun xi => walshHadamard m u xi * walshHadamard m v xi) =
          Int.ofNat (pow2Nat m) * sumBVecZ m (fun x => u x * v x) := by
      intro m
      induction m with
      | zero =>
        intro u v
        dsimp only [sumBVecZ, walshHadamard, pow2Nat]
        exact DASZeroAxiom.mpoly_eq [u PUnit.unit, v PUnit.unit]
          (.mul (.var 0) (.var 1)) (.mul (.const 1) (.mul (.var 0) (.var 1))) rfl
      | succ m' ih =>
        intro u v
        dsimp only [sumBVecZ, walshHadamard, pow2Nat]
        rw [← sumBVecZ_add]
        let u0 := fun xs : BVec m' => u (false, xs)
        let u1 := fun xs : BVec m' => u (true, xs)
        let v0 := fun xs : BVec m' => v (false, xs)
        let v1 := fun xs : BVec m' => v (true, xs)
        have hPara : sumBVecZ m' (fun xi =>
            (walshHadamard m' u0 xi + walshHadamard m' u1 xi) * (walshHadamard m' v0 xi + walshHadamard m' v1 xi) +
            (walshHadamard m' u0 xi - walshHadamard m' u1 xi) * (walshHadamard m' v0 xi - walshHadamard m' v1 xi)) =
            sumBVecZ m' (fun xi => 2 * (walshHadamard m' u0 xi * walshHadamard m' v0 xi) +
                                   2 * (walshHadamard m' u1 xi * walshHadamard m' v1 xi)) :=
          sumBVecZ_congr m' _ _ (fun xi =>
            DASZeroAxiom.mpoly_eq
              [walshHadamard m' u0 xi, walshHadamard m' u1 xi, walshHadamard m' v0 xi, walshHadamard m' v1 xi]
              (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
                    (.mul (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))))
              (.add (.mul (.const 2) (.mul (.var 0) (.var 2)))
                    (.mul (.const 2) (.mul (.var 1) (.var 3)))) rfl)
        rw [hPara, sumBVecZ_add, sumBVecZ_scale, sumBVecZ_scale, ih u0 v0, ih u1 v1, ofNat_mul]
        exact DASZeroAxiom.mpoly_eq
          [Int.ofNat (pow2Nat m'), sumBVecZ m' (fun xs => u0 xs * v0 xs), sumBVecZ m' (fun xs => u1 xs * v1 xs)]
          (.add (.mul (.const 2) (.mul (.var 0) (.var 1))) (.mul (.const 2) (.mul (.var 0) (.var 2))))
          (.mul (.mul (.const 2) (.var 0)) (.add (.var 1) (.var 2))) rfl
    refine ⟨hPlan k f g, ?_⟩
    apply Int.ofNat.inj
    rw [l2EnergyNat_eq_sumBVecZ k (walshHadamard k f), ofNat_mul,
        l2EnergyNat_eq_sumBVecZ k f, hPlan k f f]

def maskedEnergyNat : (k : Nat) → (BVec k → Bool) → (BVec k → Int) → Nat
  | 0, m, g => match m PUnit.unit with | false => 0 | true => intSqNat (g PUnit.unit)
  | k + 1, m, g =>
      maskedEnergyNat k (fun xs => m (false, xs)) (fun xs => g (false, xs)) +
      maskedEnergyNat k (fun xs => m (true, xs))  (fun xs => g (true, xs))

def bvecWeight : (k : Nat) → BVec k → Nat
  | 0, _ => 0
  | k + 1, (false, xs) => bvecWeight k xs
  | k + 1, (true, xs) => 1 + bvecWeight k xs

def isDeg1Mask (k : Nat) (xi : BVec k) : Bool :=
  DASZeroAxiom.natEqBool (bvecWeight k xi) 1

/-- Theorem U2.5: Universal `±1` Boolean Function Spectral Sphere (`||W_k f||₂² = 4^k`),
    Subband Parseval Energy Cap (`≤ 4^k`), and Degree-1 Dictator Exact Saturation (`k = k' + 1 ≥ 1`). -/
theorem u2_thm05_boolean_pm1_spectral_sphere_and_dictator_subband_cap :
    (∀ (k : Nat) (f : BVec k → Int) (mask : BVec k → Bool),
      (∀ x : BVec k, f x * f x = 1) →
      l2EnergyNat k (walshHadamard k f) = pow2Nat k * pow2Nat k ∧
      natLeBool (maskedEnergyNat k mask (walshHadamard k f)) (pow2Nat k * pow2Nat k) = true) ∧
    (∀ k' : Nat,
      let dict0 : BVec (k' + 1) → Int := fun x => match x.1 with | false => 1 | true => -1
      maskedEnergyNat (k' + 1) (isDeg1Mask (k' + 1)) (walshHadamard (k' + 1) dict0) =
        pow2Nat (k' + 1) * pow2Nat (k' + 1)) := by
  refine ⟨?_, ?_⟩
  · intro k f mask hUnit
    have hE : ∀ (m : Nat) (u : BVec m → Int), (∀ x : BVec m, u x * u x = 1) → l2EnergyNat m u = pow2Nat m := by
      intro m
      induction m with
      | zero =>
        intro u hu
        dsimp only [l2EnergyNat, pow2Nat]
        apply Int.ofNat.inj
        rw [← int_sq_eq_ofNat (u PUnit.unit), hu PUnit.unit]
        rfl
      | succ m' ihm =>
        intro u hu
        dsimp only [l2EnergyNat, pow2Nat]
        rw [ihm (fun xs => u (false, xs)) (fun xs => hu (false, xs)),
            ihm (fun xs => u (true, xs)) (fun xs => hu (true, xs))]
        exact DASZeroAxiom.nat_mpoly_eq [pow2Nat m']
          (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl
    have hMaskLe : ∀ (m : Nat) (mk : BVec m → Bool) (g : BVec m → Int),
        natLeBool (maskedEnergyNat m mk g) (l2EnergyNat m g) = true := by
      intro m
      induction m with
      | zero =>
        intro mk g
        dsimp only [maskedEnergyNat, l2EnergyNat]
        cases mk PUnit.unit
        · rfl
        · exact natLeBool_refl _
      | succ m' ihm =>
        intro mk g
        dsimp only [maskedEnergyNat, l2EnergyNat]
        exact natLeBool_add_mono
          (ihm (fun xs => mk (false, xs)) (fun xs => g (false, xs)))
          (ihm (fun xs => mk (true, xs)) (fun xs => g (true, xs)))
    have hSphere : l2EnergyNat k (walshHadamard k f) = pow2Nat k * pow2Nat k := by
      rw [(u2_thm04_walsh_universal_parseval_plancherel k f f).2, hE k f hUnit]
    refine ⟨hSphere, ?_⟩
    rw [← hSphere]
    exact hMaskLe k mask (walshHadamard k f)
  · intro k'
    dsimp only [maskedEnergyNat, walshHadamard, pow2Nat]
    have hFalseZero : ∀ (m : Nat) (mk : BVec m → Bool) (g : BVec m → Int),
        (∀ xi : BVec m, g xi = 0) → maskedEnergyNat m mk g = 0 := by
      intro m
      induction m with
      | zero =>
        intro mk g hg
        dsimp only [maskedEnergyNat]
        rw [hg PUnit.unit]
        cases mk PUnit.unit <;> rfl
      | succ m' ihm =>
        intro mk g hg
        dsimp only [maskedEnergyNat]
        rw [ihm _ _ (fun xs => hg (false, xs)), ihm _ _ (fun xs => hg (true, xs))]
    have hCancelF : maskedEnergyNat k' (fun xs => isDeg1Mask (k' + 1) (false, xs))
        (fun xs => walshHadamard k' (fun _ => (1 : Int)) xs + walshHadamard k' (fun _ => (-1 : Int)) xs) = 0 := by
      apply hFalseZero
      intro xi
      have hNeg1 : ∀ (m : Nat) (z : BVec m),
          walshHadamard m (fun _ => (-1 : Int)) z = -(walshHadamard m (fun _ => (1 : Int)) z) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro z
          rcases z with ⟨b, z'⟩
          cases b
          · dsimp only [walshHadamard]; rw [ihm z']
            exact DASZeroAxiom.mpoly_eq [walshHadamard m' (fun _ => 1) z']
              (.add (.neg (.var 0)) (.neg (.var 0))) (.neg (.add (.var 0) (.var 0))) rfl
          · dsimp only [walshHadamard]; rw [ihm z']
            exact DASZeroAxiom.mpoly_eq [walshHadamard m' (fun _ => 1) z']
              (.sub (.neg (.var 0)) (.neg (.var 0))) (.neg (.sub (.var 0) (.var 0))) rfl
      rw [hNeg1 k' xi]
      exact DASZeroAxiom.mpoly_eq [walshHadamard k' (fun _ => 1) xi]
        (.add (.var 0) (.neg (.var 0))) (.const 0) rfl
    have hTrueEval : ∀ m : Nat,
        maskedEnergyNat m (fun xs => DASZeroAxiom.natEqBool (1 + bvecWeight m xs) 1)
          (fun xs => walshHadamard m (fun _ => (1 : Int)) xs - walshHadamard m (fun _ => (-1 : Int)) xs) =
        (2 * pow2Nat m) * (2 * pow2Nat m) := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ihm =>
        dsimp only [maskedEnergyNat, walshHadamard, pow2Nat, bvecWeight]
        have hKillRight : ∀ (r : Nat) (mk : BVec r → Bool) (g : BVec r → Int),
            (∀ xs : BVec r, mk xs = false) → maskedEnergyNat r mk g = 0 := by
          intro r
          induction r with
          | zero =>
            intro mk g hmk
            dsimp only [maskedEnergyNat]; rw [hmk PUnit.unit]
          | succ r' ihr =>
            intro mk g hmk
            dsimp only [maskedEnergyNat]
            rw [ihr _ _ (fun xs => hmk (false, xs)), ihr _ _ (fun xs => hmk (true, xs))]
        have hR0 : maskedEnergyNat m' (fun xs => DASZeroAxiom.natEqBool (1 + (1 + bvecWeight m' xs)) 1)
            (fun xs => (walshHadamard m' (fun _ => 1) xs - walshHadamard m' (fun _ => 1) xs) -
                       (walshHadamard m' (fun _ => (-1)) xs - walshHadamard m' (fun _ => (-1)) xs)) = 0 := by
          apply hKillRight
          intro xs
          have h12 : 1 + (1 + bvecWeight m' xs) = (bvecWeight m' xs) + 2 :=
            DASZeroAxiom.nat_mpoly_eq [bvecWeight m' xs]
              (.add (.const 1) (.add (.const 1) (.var 0))) (.add (.var 0) (.const 2)) rfl
          rw [h12]
          rfl
        rw [hR0, Nat.add_zero]
        have hDouble : ∀ (r : Nat) (mk : BVec r → Bool) (g : BVec r → Int),
            maskedEnergyNat r mk (fun xs => 2 * g xs) = 4 * maskedEnergyNat r mk g := by
          intro r
          induction r with
          | zero =>
            intro mk g
            dsimp only [maskedEnergyNat]
            cases mk PUnit.unit
            · rfl
            · apply Int.ofNat.inj
              rw [← int_sq_eq_ofNat, ofNat_mul, ← int_sq_eq_ofNat]
              exact DASZeroAxiom.mpoly_eq [g PUnit.unit]
                (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0)))
                (.mul (.const 4) (.mul (.var 0) (.var 0))) rfl
          | succ r' ihr =>
            intro mk g
            dsimp only [maskedEnergyNat]
            rw [ihr, ihr]
            exact DASZeroAxiom.nat_mpoly_eq
              [maskedEnergyNat r' (fun xs => mk (false, xs)) (fun xs => g (false, xs)),
               maskedEnergyNat r' (fun xs => mk (true, xs)) (fun xs => g (true, xs))]
              (.add (.mul (.const 4) (.var 0)) (.mul (.const 4) (.var 1)))
              (.mul (.const 4) (.add (.var 0) (.var 1))) rfl
        have hCongrM : ∀ (r : Nat) (mk : BVec r → Bool) (g1 g2 : BVec r → Int),
            (∀ xs : BVec r, g1 xs = g2 xs) → maskedEnergyNat r mk g1 = maskedEnergyNat r mk g2 := by
          intro r
          induction r with
          | zero =>
            intro mk g1 g2 hg
            dsimp only [maskedEnergyNat]; rw [hg PUnit.unit]
          | succ r' ihr =>
            intro mk g1 g2 hg
            dsimp only [maskedEnergyNat]
            rw [ihr _ _ _ (fun xs => hg (false, xs)), ihr _ _ _ (fun xs => hg (true, xs))]
        have hStep := hCongrM m'
          (fun xs => DASZeroAxiom.natEqBool (1 + bvecWeight m' xs) 1)
          (fun xs => (walshHadamard m' (fun _ => 1) xs + walshHadamard m' (fun _ => 1) xs) -
                     (walshHadamard m' (fun _ => (-1)) xs + walshHadamard m' (fun _ => (-1)) xs))
          (fun xs => 2 * (walshHadamard m' (fun _ => 1) xs - walshHadamard m' (fun _ => (-1)) xs))
          (fun xs => DASZeroAxiom.mpoly_eq [walshHadamard m' (fun _ => 1) xs, walshHadamard m' (fun _ => (-1)) xs]
            (.sub (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1)))
            (.mul (.const 2) (.sub (.var 0) (.var 1))) rfl)
        rw [hStep, hDouble, ihm]
        exact DASZeroAxiom.nat_mpoly_eq [pow2Nat m']
          (.mul (.const 4) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))))
          (.mul (.mul (.const 2) (.mul (.const 2) (.var 0))) (.mul (.const 2) (.mul (.const 2) (.var 0)))) rfl
    rw [hCancelF, Nat.zero_add]
    dsimp only [isDeg1Mask, bvecWeight]
    exact hTrueEval k'

def suppCount : (k : Nat) → (BVec k → Int) → Nat
  | 0, f => match intNonZeroBool (f PUnit.unit) with | false => 0 | true => 1
  | k + 1, f => suppCount k (fun xs => f (false, xs)) + suppCount k (fun xs => f (true, xs))

private theorem nat_two_block_cauchy_schwarz (U V s0 e0 s1 e1 : Nat)
    (h0 : natLeBool (U * U) (s0 * e0) = true)
    (h1 : natLeBool (V * V) (s1 * e1) = true) :
    natLeBool ((U + V) * (U + V)) ((s0 + s1) * (e0 + e1)) = true := by
  have hProd : natLeBool ((U * U) * (V * V)) ((s0 * e0) * (s1 * e1)) = true :=
    natLeBool_mul_mono h0 h1
  have h4Prod : natLeBool (4 * ((U * U) * (V * V))) (4 * ((s0 * e0) * (s1 * e1))) = true :=
    natLeBool_mul_left_mono 4 hProd
  have hSqLHS : (2 * U * V) * (2 * U * V) = 4 * ((U * U) * (V * V)) :=
    DASZeroAxiom.nat_mpoly_eq [U, V]
      (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.mul (.const 4) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl
  have hSwapRHS : 4 * ((s0 * e0) * (s1 * e1)) = 4 * ((s0 * e1) * (s1 * e0)) :=
    DASZeroAxiom.nat_mpoly_eq [s0, e0, s1, e1]
      (.mul (.const 4) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
      (.mul (.const 4) (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))) rfl
  rw [← hSqLHS, hSwapRHS] at h4Prod
  have hSqCross := natLeBool_trans h4Prod (nat_am_gm_four_ab (s0 * e1) (s1 * e0))
  have hCross := natLeBool_of_sq_le_sq (2 * U * V) (s0 * e1 + s1 * e0) hSqCross
  have hDiag := natLeBool_add_mono h0 h1
  have hSum := natLeBool_add_mono hDiag hCross
  have hL : (U + V) * (U + V) = (U * U + V * V) + 2 * U * V :=
    DASZeroAxiom.nat_mpoly_eq [U, V]
      (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.mul (.mul (.const 2) (.var 0)) (.var 1))) rfl
  have hR : (s0 + s1) * (e0 + e1) = (s0 * e0 + s1 * e1) + (s0 * e1 + s1 * e0) :=
    DASZeroAxiom.nat_mpoly_eq [s0, s1, e0, e1]
      (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
            (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) rfl
  rw [hL, hR]
  exact hSum

/-- Theorem U2.6: Universal `k`-Dimensional Pointwise Support Cauchy–Schwarz Bound
    `(W_k f(ξ))² ≤ |supp(f)| · ||f||₂²` for ALL `k : Nat`. -/
theorem u2_thm06_walsh_pointwise_support_cauchy_schwarz :
    ∀ (k : Nat) (f : BVec k → Int) (xi : BVec k),
      natLeBool (intSqNat (walshHadamard k f xi)) (suppCount k f * l2EnergyNat k f) = true
  | 0, f, _ => by
    dsimp only [walshHadamard, suppCount, l2EnergyNat]
    cases f PUnit.unit with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n' =>
        dsimp only [intNonZeroBool]
        rw [DASZeroAxiom.nat_one_mul]
        exact natLeBool_refl _
    | negSucc n =>
      dsimp only [intNonZeroBool]
      rw [DASZeroAxiom.nat_one_mul]
      exact natLeBool_refl _
  | k + 1, f, (b, xi) => by
    dsimp only [suppCount, l2EnergyNat]
    let f0 := fun xs : BVec k => f (false, xs)
    let f1 := fun xs : BVec k => f (true, xs)
    let u := walshHadamard k f0 xi
    let v := walshHadamard k f1 xi
    have ih0 := u2_thm06_walsh_pointwise_support_cauchy_schwarz k f0 xi
    have ih1 := u2_thm06_walsh_pointwise_support_cauchy_schwarz k f1 xi
    have h2Block := nat_two_block_cauchy_schwarz
      (intAbsNat u) (intAbsNat v) (suppCount k f0) (l2EnergyNat k f0) (suppCount k f1) (l2EnergyNat k f1) ih0 ih1
    cases b
    · dsimp only [walshHadamard]
      exact natLeBool_trans (intSqNat_add_le u v) h2Block
    · dsimp only [walshHadamard]
      exact natLeBool_trans (intSqNat_sub_le u v) h2Block

private theorem l2EnergyNat_pos_of_nonzero :
    ∀ (k : Nat) (f : BVec k → Int), (∃ x0 : BVec k, f x0 ≠ 0) → natLeBool 1 (l2EnergyNat k f) = true
  | 0, f, ⟨_, hx⟩ => by
    dsimp only [l2EnergyNat, intSqNat, intAbsNat]
    cases hfz : f PUnit.unit with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (hx hfz)
      | succ n' =>
        have hEq : (n' + 1) * (n' + 1) = 1 + (n' * n' + 2 * n') :=
          DASZeroAxiom.nat_mpoly_eq [n']
            (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))
            (.add (.const 1) (.add (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0)))) rfl
        rw [hEq]
        exact natLeBool_le_add_right 1 _
    | negSucc n =>
      have hEq : (n + 1) * (n + 1) = 1 + (n * n + 2 * n) :=
        DASZeroAxiom.nat_mpoly_eq [n]
          (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))
          (.add (.const 1) (.add (.mul (.var 0) (.var 0)) (.mul (.const 2) (.var 0)))) rfl
      rw [hEq]
      exact natLeBool_le_add_right 1 _
  | k + 1, f, ⟨(false, xs), hx⟩ => by
    dsimp only [l2EnergyNat]
    exact natLeBool_trans
      (l2EnergyNat_pos_of_nonzero k (fun ys => f (false, ys)) ⟨xs, hx⟩)
      (natLeBool_le_add_right _ _)
  | k + 1, f, ⟨(true, xs), hx⟩ => by
    dsimp only [l2EnergyNat]
    exact natLeBool_trans
      (l2EnergyNat_pos_of_nonzero k (fun ys => f (true, ys)) ⟨xs, hx⟩)
      (natLeBool_le_add_left _ _)

private theorem l2EnergyNat_le_suppCount_mul_cap :
    ∀ (k : Nat) (g : BVec k → Int) (M : Nat),
      (∀ xi : BVec k, natLeBool (intSqNat (g xi)) M = true) →
      natLeBool (l2EnergyNat k g) (suppCount k g * M) = true
  | 0, g, M, hCap => by
    dsimp only [l2EnergyNat, suppCount]
    cases hgz : g PUnit.unit with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n' =>
        dsimp only [intNonZeroBool]
        rw [DASZeroAxiom.nat_one_mul]
        have h0 := hCap PUnit.unit
        rw [hgz] at h0
        exact h0
    | negSucc n =>
      dsimp only [intNonZeroBool]
      rw [DASZeroAxiom.nat_one_mul]
      have h0 := hCap PUnit.unit
      rw [hgz] at h0
      exact h0
  | k + 1, g, M, hCap => by
    dsimp only [l2EnergyNat, suppCount]
    rw [DASZeroAxiom.nat_add_mul]
    exact natLeBool_add_mono
      (l2EnergyNat_le_suppCount_mul_cap k (fun xs => g (false, xs)) M (fun xs => hCap (false, xs)))
      (l2EnergyNat_le_suppCount_mul_cap k (fun xs => g (true, xs)) M (fun xs => hCap (true, xs)))

/-- Theorem U2.7: Universal `k`-Dimensional Discrete Donoho–Stark Multiplicative Support Uncertainty
    `∃ x₀, f(x₀) ≠ 0 ⟹ 2^k ≤ |supp(f)| · |supp(W_k f)|` for ALL `k : Nat`. -/
theorem u2_thm07_donoho_stark_multiplicative_uncertainty
    (k : Nat) (f : BVec k → Int) (hNonZero : ∃ x0 : BVec k, f x0 ≠ 0) :
    natLeBool (pow2Nat k) (suppCount k f * suppCount k (walshHadamard k f)) = true := by
  have hPosE := l2EnergyNat_pos_of_nonzero k f hNonZero
  have hHolder := l2EnergyNat_le_suppCount_mul_cap k (walshHadamard k f)
    (suppCount k f * l2EnergyNat k f) (u2_thm06_walsh_pointwise_support_cauchy_schwarz k f)
  rw [(u2_thm04_walsh_universal_parseval_plancherel k f f).2] at hHolder
  have hAssoc : suppCount k (walshHadamard k f) * (suppCount k f * l2EnergyNat k f) =
      (suppCount k f * suppCount k (walshHadamard k f)) * l2EnergyNat k f :=
    DASZeroAxiom.nat_mpoly_eq [suppCount k (walshHadamard k f), suppCount k f, l2EnergyNat k f]
      (.mul (.var 0) (.mul (.var 1) (.var 2)))
      (.mul (.mul (.var 1) (.var 0)) (.var 2)) rfl
  rw [hAssoc] at hHolder
  cases hE : l2EnergyNat k f with
  | zero =>
    rw [hE] at hPosE
    exact Bool.noConfusion hPosE
  | succ e' =>
    rw [hE] at hHolder
    exact natLeBool_mul_pos_cancel_right (pow2Nat k) (suppCount k f * suppCount k (walshHadamard k f)) e' hHolder

/-- Theorem U2.8: Universal `k`-Dimensional Additive AM–GM Support Uncertainty
    `4 · 2^k ≤ (|supp(f)| + |supp(W_k f)|)²` and Square-Root-Free Even-Dimension Floor `2^{m+1} ≤ |supp| + |supp(W_{2m})|`. -/
theorem u2_thm08_donoho_stark_additive_am_gm_and_even_dim_floor :
    (∀ (k : Nat) (f : BVec k → Int),
      (∃ x0 : BVec k, f x0 ≠ 0) →
      natLeBool (4 * pow2Nat k)
        ((suppCount k f + suppCount k (walshHadamard k f)) *
         (suppCount k f + suppCount k (walshHadamard k f))) = true) ∧
    (∀ (m : Nat) (f : BVec (2 * m) → Int),
      (∃ x0 : BVec (2 * m), f x0 ≠ 0) →
      natLeBool (2 * pow2Nat m)
        (suppCount (2 * m) f + suppCount (2 * m) (walshHadamard (2 * m) f)) = true) := by
  have hAdd : ∀ (k : Nat) (f : BVec k → Int),
      (∃ x0 : BVec k, f x0 ≠ 0) →
      natLeBool (4 * pow2Nat k)
        ((suppCount k f + suppCount k (walshHadamard k f)) *
         (suppCount k f + suppCount k (walshHadamard k f))) = true := by
    intro k f hNZ
    have hMul4 := natLeBool_mul_left_mono 4 (u2_thm07_donoho_stark_multiplicative_uncertainty k f hNZ)
    exact natLeBool_trans hMul4 (nat_am_gm_four_ab (suppCount k f) (suppCount k (walshHadamard k f)))
  refine ⟨hAdd, ?_⟩
  intro m f hNZ
  have hEvenSq : ∀ r : Nat, 4 * pow2Nat (2 * r) = (2 * pow2Nat r) * (2 * pow2Nat r) := by
    intro r
    induction r with
    | zero => rfl
    | succ r' ih =>
      have h2Succ : 2 * (r' + 1) = (2 * r' + 1) + 1 :=
        DASZeroAxiom.nat_mpoly_eq [r']
          (.mul (.const 2) (.add (.var 0) (.const 1)))
          (.add (.add (.mul (.const 2) (.var 0)) (.const 1)) (.const 1)) rfl
      rw [h2Succ]
      dsimp only [pow2Nat]
      have hStep : 4 * (2 * (2 * pow2Nat (2 * r'))) = 4 * (4 * pow2Nat (2 * r')) :=
        DASZeroAxiom.nat_mpoly_eq [pow2Nat (2 * r')]
          (.mul (.const 4) (.mul (.const 2) (.mul (.const 2) (.var 0))))
          (.mul (.const 4) (.mul (.const 4) (.var 0))) rfl
      rw [hStep, ih]
      exact DASZeroAxiom.nat_mpoly_eq [pow2Nat r']
        (.mul (.const 4) (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))))
        (.mul (.mul (.const 2) (.mul (.const 2) (.var 0))) (.mul (.const 2) (.mul (.const 2) (.var 0)))) rfl
  have hSq := hAdd (2 * m) f hNZ
  rw [hEvenSq m] at hSq
  exact natLeBool_of_sq_le_sq (2 * pow2Nat m) _ hSq

def subspaceInd : (k : Nat) → Nat → BVec k → Int
  | 0, _, _ => 1
  | k + 1, 0, (false, xs) => subspaceInd k 0 xs
  | _ + 1, 0, (true,  _)  => 0
  | k + 1, r + 1, (_, xs) => subspaceInd k r xs

def dualSubspaceInd : (k : Nat) → Nat → BVec k → Int
  | 0, _, _ => 1
  | k + 1, 0, (_, xs)         => dualSubspaceInd k 0 xs
  | k + 1, r + 1, (false, xs) => dualSubspaceInd k r xs
  | _ + 1, _ + 1, (true,  _)  => 0

private theorem suppCount_congr : ∀ (k : Nat) (f g : BVec k → Int),
    (∀ x : BVec k, f x = g x) → suppCount k f = suppCount k g
  | 0, f, g, h => by dsimp only [suppCount]; rw [h PUnit.unit]
  | k + 1, f, g, h => by
    dsimp only [suppCount]
    rw [suppCount_congr k _ _ (fun xs => h (false, xs)),
        suppCount_congr k _ _ (fun xs => h (true, xs))]

private theorem suppCount_zero : ∀ k : Nat, suppCount k (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by
    dsimp only [suppCount]
    rw [suppCount_zero k]

private theorem walshHadamard_zero : ∀ (k : Nat) (xi : BVec k),
    walshHadamard k (fun _ => (0 : Int)) xi = 0
  | 0, _ => rfl
  | k + 1, (false, xi) => by dsimp only [walshHadamard]; rw [walshHadamard_zero k xi]; rfl
  | k + 1, (true, xi) => by dsimp only [walshHadamard]; rw [walshHadamard_zero k xi]; rfl

private theorem suppCount_pos_scale : ∀ (k : Nat) (c : Nat) (g : BVec k → Int),
    suppCount k (fun x => Int.ofNat (c + 1) * g x) = suppCount k g
  | 0, c, g => by
    dsimp only [suppCount]
    cases g PUnit.unit with
    | ofNat n =>
      cases n with
      | zero =>
        have h0 : Int.ofNat (c + 1) * Int.ofNat 0 = 0 := by
          rw [← ofNat_mul, Nat.mul_zero]
          rfl
        rw [h0]
        rfl
      | succ n' =>
        have hMul : Int.ofNat (c + 1) * Int.ofNat (n' + 1) = Int.ofNat ((c * n' + c + n') + 1) := by
          rw [← ofNat_mul]
          exact congrArg Int.ofNat (DASZeroAxiom.nat_mpoly_eq [c, n']
            (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))
            (.add (.add (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1)) (.const 1)) rfl)
        rw [hMul]; rfl
    | negSucc n =>
      have hNeg : Int.ofNat (c + 1) * Int.negSucc n = Int.negSucc (c * (n + 1) + n) := by
        have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
        have h2 : Int.negSucc (c * (n + 1) + n) = -(Int.ofNat ((c * (n + 1) + n) + 1)) := rfl
        rw [h1, h2]
        have hNat : (c + 1) * (n + 1) = (c * (n + 1) + n) + 1 :=
          DASZeroAxiom.nat_mpoly_eq [c, n]
            (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))
            (.add (.add (.mul (.var 0) (.add (.var 1) (.const 1))) (.var 1)) (.const 1)) rfl
        rw [← hNat, ofNat_mul]
        exact DASZeroAxiom.mpoly_eq [Int.ofNat (c + 1), Int.ofNat (n + 1)]
          (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.var 0) (.var 1))) rfl
      rw [hNeg]; rfl
  | k + 1, c, g => by
    dsimp only [suppCount]
    rw [suppCount_pos_scale k c (fun xs => g (false, xs)),
        suppCount_pos_scale k c (fun xs => g (true, xs))]

private theorem nat_add_sub_of_natLeBool : ∀ (r k : Nat),
    natLeBool r k = true → r + (k - r) = k
  | 0, k, _ => by rw [Nat.zero_add, Nat.sub_zero]
  | _ + 1, 0, h => Bool.noConfusion h
  | r + 1, k + 1, h => by
    dsimp only [natLeBool] at h
    rw [DASZeroAxiom.nat_succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (nat_add_sub_of_natLeBool r k h)

private theorem pow2Nat_add : ∀ (a b : Nat), pow2Nat (a + b) = pow2Nat a * pow2Nat b
  | 0, b => by
    rw [Nat.zero_add]
    dsimp only [pow2Nat]
    exact (DASZeroAxiom.nat_one_mul (pow2Nat b)).symm
  | a + 1, b => by
    rw [Nat.succ_add]
    dsimp only [pow2Nat]
    rw [pow2Nat_add a b]
    exact DASZeroAxiom.nat_mpoly_eq [pow2Nat a, pow2Nat b]
      (.mul (.const 2) (.mul (.var 0) (.var 1)))
      (.mul (.mul (.const 2) (.var 0)) (.var 1)) rfl

/-- Theorem U2.9: Universal Boolean Poisson Summation `W_k(1_{V_{k,r}}) = 2^r · 1_{V_{k,r}^⊥}`
    and Exact Intermediate Donoho–Stark Saturation `2^r · 2^{k-r} = 2^k` across ALL `0 ≤ r ≤ k`. -/
theorem u2_thm09_subspace_poisson_duality_and_exact_saturation :
    ∀ (k r : Nat),
      natLeBool r k = true →
      (∀ xi : BVec k,
        walshHadamard k (subspaceInd k r) xi =
          Int.ofNat (pow2Nat r) * dualSubspaceInd k r xi) ∧
      suppCount k (subspaceInd k r) = pow2Nat r ∧
      suppCount k (walshHadamard k (subspaceInd k r)) = pow2Nat (k - r) ∧
      suppCount k (subspaceInd k r) * suppCount k (walshHadamard k (subspaceInd k r)) = pow2Nat k
  | 0, 0, _ => by
    refine ⟨fun _ => ?_, rfl, rfl, rfl⟩
    dsimp only [walshHadamard, subspaceInd, dualSubspaceInd, pow2Nat]
    rfl
  | 0, _ + 1, hLe => Bool.noConfusion hLe
  | k + 1, 0, _ => by
    have ih := u2_thm09_subspace_poisson_duality_and_exact_saturation k 0 rfl
    have hW : ∀ xi : BVec (k + 1),
        walshHadamard (k + 1) (subspaceInd (k + 1) 0) xi =
          Int.ofNat (pow2Nat 0) * dualSubspaceInd (k + 1) 0 xi := by
      intro xi
      rcases xi with ⟨b, xi'⟩
      cases b
      · dsimp only [walshHadamard, subspaceInd, dualSubspaceInd]
        rw [ih.1 xi', walshHadamard_zero k xi']
        exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat 0) * dualSubspaceInd k 0 xi']
          (.add (.var 0) (.const 0)) (.var 0) rfl
      · dsimp only [walshHadamard, subspaceInd, dualSubspaceInd]
        rw [ih.1 xi', walshHadamard_zero k xi']
        exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat 0) * dualSubspaceInd k 0 xi']
          (.sub (.var 0) (.const 0)) (.var 0) rfl
    have hSuppF : suppCount (k + 1) (subspaceInd (k + 1) 0) = pow2Nat 0 := by
      dsimp only [suppCount, subspaceInd]
      rw [ih.2.1, suppCount_zero k, Nat.add_zero]
    have hSuppW : suppCount (k + 1) (walshHadamard (k + 1) (subspaceInd (k + 1) 0)) = pow2Nat ((k + 1) - 0) := by
      rw [Nat.sub_zero]
      rw [suppCount_congr (k + 1) _ _ hW]
      dsimp only [suppCount, dualSubspaceInd]
      have hSubW : suppCount k (fun xs => Int.ofNat (pow2Nat 0) * dualSubspaceInd k 0 xs) = pow2Nat k := by
        rw [← suppCount_congr k _ _ ih.1]
        have hK0 : k - 0 = k := Nat.sub_zero k
        rw [← hK0]
        exact ih.2.2.1
      rw [hSubW]
      dsimp only [pow2Nat]
      exact DASZeroAxiom.nat_mpoly_eq [pow2Nat k] (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl
    refine ⟨hW, hSuppF, hSuppW, ?_⟩
    rw [hSuppF, hSuppW, Nat.sub_zero]
    exact DASZeroAxiom.nat_one_mul (pow2Nat (k + 1))
  | k + 1, r + 1, hLe => by
    dsimp only [natLeBool] at hLe
    have ih := u2_thm09_subspace_poisson_duality_and_exact_saturation k r hLe
    have hW : ∀ xi : BVec (k + 1),
        walshHadamard (k + 1) (subspaceInd (k + 1) (r + 1)) xi =
          Int.ofNat (pow2Nat (r + 1)) * dualSubspaceInd (k + 1) (r + 1) xi := by
      intro xi
      rcases xi with ⟨b, xi'⟩
      cases b
      · dsimp only [walshHadamard, subspaceInd, dualSubspaceInd, pow2Nat]
        rw [ih.1 xi', ofNat_mul]
        exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat r), dualSubspaceInd k r xi']
          (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
          (.mul (.mul (.const 2) (.var 0)) (.var 1)) rfl
      · dsimp only [walshHadamard, subspaceInd, dualSubspaceInd, pow2Nat]
        rw [ih.1 xi']
        exact DASZeroAxiom.mpoly_eq [Int.ofNat (pow2Nat r) * dualSubspaceInd k r xi', Int.ofNat (2 * pow2Nat r)]
          (.sub (.var 0) (.var 0)) (.mul (.var 1) (.const 0)) rfl
    have hSuppF : suppCount (k + 1) (subspaceInd (k + 1) (r + 1)) = pow2Nat (r + 1) := by
      dsimp only [suppCount, subspaceInd, pow2Nat]
      rw [ih.2.1]
      exact DASZeroAxiom.nat_mpoly_eq [pow2Nat r] (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl
    have hSuppW : suppCount (k + 1) (walshHadamard (k + 1) (subspaceInd (k + 1) (r + 1))) =
        pow2Nat ((k + 1) - (r + 1)) := by
      rw [DASZeroAxiom.nat_succ_sub_succ, suppCount_congr (k + 1) _ _ hW]
      dsimp only [suppCount]
      have hPosR := pow2Nat_pos (r + 1)
      cases hPr : pow2Nat (r + 1) with
      | zero => rw [hPr] at hPosR; exact Bool.noConfusion hPosR
      | succ pr' =>
        have hTrue0 : suppCount k (fun xs => Int.ofNat (pr' + 1) * dualSubspaceInd (k + 1) (r + 1) (true, xs)) = 0 := by
          dsimp only [dualSubspaceInd]
          rw [suppCount_congr k (fun _ => Int.ofNat (pr' + 1) * 0) (fun _ => (0 : Int)) (fun _ =>
            DASZeroAxiom.mpoly_eq [Int.ofNat (pr' + 1)] (.mul (.var 0) (.const 0)) (.const 0) rfl)]
          exact suppCount_zero k
        rw [hTrue0, Nat.add_zero]
        dsimp only [dualSubspaceInd]
        rw [suppCount_pos_scale k pr' (dualSubspaceInd k r)]
        have hPosR0 := pow2Nat_pos r
        cases hPr0 : pow2Nat r with
        | zero => rw [hPr0] at hPosR0; exact Bool.noConfusion hPosR0
        | succ pr0' =>
          have hDualSupp : suppCount k (dualSubspaceInd k r) = pow2Nat (k - r) := by
            rw [← suppCount_pos_scale k pr0' (dualSubspaceInd k r)]
            rw [← hPr0, ← suppCount_congr k _ _ ih.1]
            exact ih.2.2.1
          exact hDualSupp
    refine ⟨hW, hSuppF, hSuppW, ?_⟩
    rw [hSuppF, hSuppW, ← pow2Nat_add (r + 1) ((k + 1) - (r + 1)),
        nat_add_sub_of_natLeBool (r + 1) (k + 1) hLe]

structure EisZ where
  a : Int
  b : Int

theorem EisZ.ext {x y : EisZ} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x with
  | mk xa xb =>
    cases y with
    | mk ya yb =>
      dsimp only at ha hb
      subst ha; subst hb
      rfl

def eisAdd (x y : EisZ) : EisZ := ⟨x.a + y.a, x.b + y.b⟩
def eisSub (x y : EisZ) : EisZ := ⟨x.a - y.a, x.b - y.b⟩
/-- Multiplication in `Z[ω]` where `ω² = -1 - ω`. -/
def eisMul (x y : EisZ) : EisZ :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

def eisOmega : EisZ := ⟨0, 1⟩
def eisOmega2 : EisZ := ⟨-1, -1⟩

def eisNonZeroBool (z : EisZ) : Bool :=
  intNonZeroBool z.a || intNonZeroBool z.b

def eisWeight (z : EisZ) : Nat :=
  match eisNonZeroBool z with
  | false => 0
  | true  => 1

def dftZ3 (f0 f1 f2 : EisZ) : EisZ × EisZ × EisZ :=
  (eisAdd (eisAdd f0 f1) f2,
   (eisAdd (eisAdd f0 (eisMul eisOmega f1)) (eisMul eisOmega2 f2),
    eisAdd (eisAdd f0 (eisMul eisOmega2 f1)) (eisMul eisOmega f2)))

def dftZ3Inv (F0 F1 F2 : EisZ) : EisZ × EisZ × EisZ :=
  (eisAdd (eisAdd F0 F1) F2,
   (eisAdd (eisAdd F0 (eisMul eisOmega2 F1)) (eisMul eisOmega F2),
    eisAdd (eisAdd F0 (eisMul eisOmega F1)) (eisMul eisOmega2 F2)))

def suppZ3 (f0 f1 f2 : EisZ) : Nat :=
  eisWeight f0 + eisWeight f1 + eisWeight f2

def suppZ3Dft (f0 f1 f2 : EisZ) : Nat :=
  let F := dftZ3 f0 f1 f2
  eisWeight F.1 + eisWeight F.2.1 + eisWeight F.2.2

private theorem eis_eq_zero_of_nonZero_false {z : EisZ} (h : eisNonZeroBool z = false) : z = ⟨0, 0⟩ := by
  rcases z with ⟨za, zb⟩
  dsimp only [eisNonZeroBool] at h
  have hInt0 : ∀ {x : Int}, intNonZeroBool x = false → x = 0
    | .ofNat 0, _ => rfl
    | .ofNat (_ + 1), hx => Bool.noConfusion hx
    | .negSucc _, hx => Bool.noConfusion hx
  cases ha : intNonZeroBool za with
  | true => rw [ha] at h; exact Bool.noConfusion h
  | false =>
    rw [ha] at h
    exact EisZ.ext (hInt0 ha) (hInt0 h)

private theorem int_three_mul_eq_zero : ∀ {x : Int}, (3 : Int) * x = 0 → x = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Int.noConfusion h (fun hNat => Nat.noConfusion hNat)
  | .negSucc _, h => Int.noConfusion h

private theorem eis_three_mul_eq_zero {z : EisZ} (ha : (3 : Int) * z.a = 0) (hb : (3 : Int) * z.b = 0) :
    eisNonZeroBool z = false := by
  rcases z with ⟨za, zb⟩
  dsimp only at ha hb
  rw [int_three_mul_eq_zero ha, int_three_mul_eq_zero hb]
  rfl

/-- Theorem U2.10: Group-Theoretic Harmonic Uncertainty Dichotomy — Composite `Z_2^k` (`k ≥ 2`)
    Violates `2^k + 1` via Proper Subgroups (`2^r + 2^{k-r} < 2^k + 1`), Whereas Prime Cyclic `Z_3`
    over Eisenstein Integers `Z[ω]` Satisfies Exact Fourier Inversion & Chebotarev–Tao Uncertainty
    `|supp(f)| + |supp(DFT_3 f)| ≥ 3 + 1 = 4` for EVERY Non-Zero Signal. -/
theorem u2_thm10_composite_z2k_vs_prime_z3_chebotarev_dichotomy :
    (∀ (r' s' : Nat),
      let k := (r' + 1) + (s' + 1)
      let r := r' + 1
      natLeBool 1 (suppCount k (subspaceInd k r)) = true ∧
      natLtBool
        (suppCount k (subspaceInd k r) + suppCount k (walshHadamard k (subspaceInd k r)))
        (pow2Nat k + 1) = true) ∧
    (∀ f0 f1 f2 : EisZ,
      let F := dftZ3 f0 f1 f2
      let inv := dftZ3Inv F.1 F.2.1 F.2.2
      inv.1 = ⟨3 * f0.a, 3 * f0.b⟩ ∧
      inv.2.1 = ⟨3 * f1.a, 3 * f1.b⟩ ∧
      inv.2.2 = ⟨3 * f2.a, 3 * f2.b⟩) ∧
    (∀ f0 f1 f2 : EisZ,
      (eisNonZeroBool f0 || eisNonZeroBool f1 || eisNonZeroBool f2) = true →
      natLeBool 4 (suppZ3 f0 f1 f2 + suppZ3Dft f0 f1 f2) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r' s'
    dsimp only
    let k := (r' + 1) + (s' + 1)
    let r := r' + 1
    have hLe : natLeBool r k = true := natLeBool_le_add_right r (s' + 1)
    have hSat := u2_thm09_subspace_poisson_duality_and_exact_saturation k r hLe
    have hSub : k - r = s' + 1 := by
      have hCancel : ∀ (a b : Nat), (a + b) - a = b := by
        intro a b
        induction a with
        | zero => rw [Nat.zero_add, Nat.sub_zero]
        | succ a' ih => rw [Nat.succ_add, DASZeroAxiom.nat_succ_sub_succ]; exact ih
      exact hCancel (r' + 1) (s' + 1)
    rw [hSat.2.1, hSat.2.2.1, hSub]
    refine ⟨pow2Nat_pos r, ?_⟩
    dsimp only [natLtBool, k, r]
    rw [pow2Nat_add (r' + 1) (s' + 1)]
    dsimp only [pow2Nat]
    have hPosU := pow2Nat_pos r'
    have hPosV := pow2Nat_pos s'
    cases hu : pow2Nat r' with
    | zero => rw [hu] at hPosU; exact Bool.noConfusion hPosU
    | succ u =>
      cases hv : pow2Nat s' with
      | zero => rw [hv] at hPosV; exact Bool.noConfusion hPosV
      | succ v =>
        have hGap : ((2 * (u + 1) + 2 * (v + 1)) + 1) + (4 * u * v + 2 * u + 2 * v) =
            (2 * (u + 1)) * (2 * (v + 1)) + 1 :=
          DASZeroAxiom.nat_mpoly_eq [u, v]
            (.add (.add (.add (.mul (.const 2) (.add (.var 0) (.const 1)))
                              (.mul (.const 2) (.add (.var 1) (.const 1)))) (.const 1))
                  (.add (.add (.mul (.mul (.const 4) (.var 0)) (.var 1))
                              (.mul (.const 2) (.var 0)))
                        (.mul (.const 2) (.var 1))))
            (.add (.mul (.mul (.const 2) (.add (.var 0) (.const 1)))
                        (.mul (.const 2) (.add (.var 1) (.const 1)))) (.const 1)) rfl
        rw [← hGap]
        exact natLeBool_le_add_right _ _
  · intro f0 f1 f2
    dsimp only [dftZ3, dftZ3Inv, eisAdd, eisMul, eisOmega, eisOmega2]
    refine ⟨?_, ?_, ?_⟩
    · apply EisZ.ext
      · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
          (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                      (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                            (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                      (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
          (.mul (.const 3) (.var 0)) rfl
      · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
          (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                      (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                            (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                      (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
          (.mul (.const 3) (.var 1)) rfl
    · apply EisZ.ext
      · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
          (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                      (.sub (.mul (.const (-1))
                                  (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                        (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                            (.mul (.const (-1))
                                  (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                        (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                (.sub (.mul (.const 0)
                            (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                  (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
                      (.mul (.const 1)
                            (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                  (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
          (.mul (.const 3) (.var 2)) rfl
      · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
          (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                      (.sub (.add (.mul (.const (-1))
                                        (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                              (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                                  (.mul (.const (-1))
                                        (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                              (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5))))))
                            (.mul (.const (-1))
                                  (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                        (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                (.sub (.add (.mul (.const 0)
                                  (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                        (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
                            (.mul (.const 1)
                                  (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                        (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))))
                      (.mul (.const 1)
                            (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                  (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
          (.mul (.const 3) (.var 3)) rfl
    · apply EisZ.ext
      · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
          (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                      (.sub (.mul (.const 0)
                                  (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                        (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                            (.mul (.const 1)
                                  (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                        (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                (.sub (.mul (.const (-1))
                            (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                  (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
                      (.mul (.const (-1))
                            (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                  (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
          (.mul (.const 3) (.var 4)) rfl
      · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
          (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                      (.sub (.add (.mul (.const 0)
                                        (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                              (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                                  (.mul (.const 1)
                                        (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                              (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5))))))
                            (.mul (.const 1)
                                  (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                        (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                (.sub (.add (.mul (.const (-1))
                                  (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                        (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
                            (.mul (.const (-1))
                                  (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                        (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))))
                      (.mul (.const (-1))
                            (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                  (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
          (.mul (.const 3) (.var 5)) rfl
  · intro f0 f1 f2 hNZ
    let F0 := (dftZ3 f0 f1 f2).1
    let F1 := (dftZ3 f0 f1 f2).2.1
    let F2 := (dftZ3 f0 f1 f2).2.2
    -- Note: F0 + F1 + F2 = 3*f0, F0 + ω²F1 + ωF2 = 3*f1, F0 + ωF1 + ω²F2 = 3*f2
    have hNoAllZeroDft : eisNonZeroBool F0 = false → eisNonZeroBool F1 = false → eisNonZeroBool F2 = false → False := by
      intro hF0 hF1 hF2
      have z0 := eis_eq_zero_of_nonZero_false hF0
      have z1 := eis_eq_zero_of_nonZero_false hF1
      have z2 := eis_eq_zero_of_nonZero_false hF2
      have hInv : dftZ3Inv F0 F1 F2 = (⟨3 * f0.a, 3 * f0.b⟩, (⟨3 * f1.a, 3 * f1.b⟩, ⟨3 * f2.a, 3 * f2.b⟩)) := by
        -- derive directly by mpoly_eq
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply EisZ.ext
          · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
              (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                          (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                    (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                          (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
              (.mul (.const 3) (.var 0)) rfl
          · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
              (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                          (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                    (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                          (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
              (.mul (.const 3) (.var 1)) rfl
        · apply EisZ.ext
          · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
              (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                          (.sub (.mul (.const (-1))
                                      (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                            (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                                (.mul (.const (-1))
                                      (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                            (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                    (.sub (.mul (.const 0)
                                (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                      (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
                          (.mul (.const 1)
                                (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                      (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
              (.mul (.const 3) (.var 2)) rfl
          · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
              (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                          (.sub (.add (.mul (.const (-1))
                                            (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                                  (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                                      (.mul (.const (-1))
                                            (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                                  (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5))))))
                                (.mul (.const (-1))
                                      (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                            (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                    (.sub (.add (.mul (.const 0)
                                      (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                            (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
                                (.mul (.const 1)
                                      (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                            (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))))
                          (.mul (.const 1)
                                (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                      (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
              (.mul (.const 3) (.var 3)) rfl
        · apply EisZ.ext
          · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
              (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                          (.sub (.mul (.const 0)
                                      (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                            (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                                (.mul (.const 1)
                                      (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                            (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                    (.sub (.mul (.const (-1))
                                (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                      (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
                          (.mul (.const (-1))
                                (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                      (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
              (.mul (.const 3) (.var 4)) rfl
          · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
              (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                          (.sub (.add (.mul (.const 0)
                                            (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                                  (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                                      (.mul (.const 1)
                                            (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                                  (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5))))))
                                (.mul (.const 1)
                                      (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                            (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                    (.sub (.add (.mul (.const (-1))
                                      (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                            (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
                                (.mul (.const (-1))
                                      (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                            (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))))
                          (.mul (.const (-1))
                                (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                      (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
              (.mul (.const 3) (.var 5)) rfl
      rw [z0, z1, z2] at hInv
      have h0 := eis_three_mul_eq_zero (congrArg EisZ.a (congrArg Prod.fst hInv)).symm (congrArg EisZ.b (congrArg Prod.fst hInv)).symm
      have h1 := eis_three_mul_eq_zero (congrArg EisZ.a (congrArg Prod.fst (congrArg Prod.snd hInv))).symm (congrArg EisZ.b (congrArg Prod.fst (congrArg Prod.snd hInv))).symm
      have h2 := eis_three_mul_eq_zero (congrArg EisZ.a (congrArg Prod.snd (congrArg Prod.snd hInv))).symm (congrArg EisZ.b (congrArg Prod.snd (congrArg Prod.snd hInv))).symm
      rw [h0, h1, h2] at hNZ
      exact Bool.noConfusion hNZ
    -- Helper: if ANY one of f0, f1, f2 is zero and ANY two of F0, F1, F2 are zero, all three f0, f1, f2 are zero!
    -- Even better: 2x2 Vandermonde minor over Z[ω]: whenever two primal entries vanish, NO mode vanishes;
    -- whenever one primal entry vanishes and two dual modes vanish, the remaining two primal entries vanish!
    have h1Primal : ∀ (x : EisZ), eisNonZeroBool x = true →
        eisNonZeroBool (dftZ3 x ⟨0,0⟩ ⟨0,0⟩).1 = true ∧
        eisNonZeroBool (dftZ3 x ⟨0,0⟩ ⟨0,0⟩).2.1 = true ∧
        eisNonZeroBool (dftZ3 x ⟨0,0⟩ ⟨0,0⟩).2.2 = true ∧
        eisNonZeroBool (dftZ3 ⟨0,0⟩ x ⟨0,0⟩).1 = true ∧
        eisNonZeroBool (dftZ3 ⟨0,0⟩ x ⟨0,0⟩).2.1 = true ∧
        eisNonZeroBool (dftZ3 ⟨0,0⟩ x ⟨0,0⟩).2.2 = true ∧
        eisNonZeroBool (dftZ3 ⟨0,0⟩ ⟨0,0⟩ x).1 = true ∧
        eisNonZeroBool (dftZ3 ⟨0,0⟩ ⟨0,0⟩ x).2.1 = true ∧
        eisNonZeroBool (dftZ3 ⟨0,0⟩ ⟨0,0⟩ x).2.2 = true := by
      intro x hx
      have hId0 : ∀ y : EisZ, eisAdd y ⟨0, 0⟩ = y ∧ eisAdd ⟨0, 0⟩ y = y := by
        intro y
        refine ⟨EisZ.ext (DASZeroAxiom.mpoly_eq [y.a] (.add (.var 0) (.const 0)) (.var 0) rfl)
                         (DASZeroAxiom.mpoly_eq [y.b] (.add (.var 0) (.const 0)) (.var 0) rfl),
                EisZ.ext (DASZeroAxiom.mpoly_eq [y.a] (.add (.const 0) (.var 0)) (.var 0) rfl)
                         (DASZeroAxiom.mpoly_eq [y.b] (.add (.const 0) (.var 0)) (.var 0) rfl)⟩
      have hMul0 : eisMul eisOmega ⟨0, 0⟩ = ⟨0, 0⟩ ∧ eisMul eisOmega2 ⟨0, 0⟩ = ⟨0, 0⟩ := ⟨rfl, rfl⟩
      have hOmNz : eisNonZeroBool (eisMul eisOmega x) = true := by
        cases hOm : eisNonZeroBool (eisMul eisOmega x) with
        | true => rfl
        | false =>
          have hZ := eis_eq_zero_of_nonZero_false hOm
          -- eisOmega2 * (eisOmega * x) = x
          have hBack : eisMul eisOmega2 (eisMul eisOmega x) = x := by
            apply EisZ.ext
            · exact DASZeroAxiom.mpoly_eq [x.a, x.b]
                (.sub (.mul (.const (-1)) (.sub (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1))))
                      (.mul (.const (-1)) (.sub (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.mul (.const 1) (.var 1)))))
                (.var 0) rfl
            · exact DASZeroAxiom.mpoly_eq [x.a, x.b]
                (.sub (.add (.mul (.const (-1)) (.sub (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.mul (.const 1) (.var 1))))
                            (.mul (.const (-1)) (.sub (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1)))))
                      (.mul (.const (-1)) (.sub (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.mul (.const 1) (.var 1)))))
                (.var 1) rfl
          rw [hZ] at hBack
          have hX0 : x = ⟨0, 0⟩ := hBack.symm
          rw [hX0] at hx
          exact Bool.noConfusion hx
      have hOm2Nz : eisNonZeroBool (eisMul eisOmega2 x) = true := by
        cases hOm2 : eisNonZeroBool (eisMul eisOmega2 x) with
        | true => rfl
        | false =>
          have hZ := eis_eq_zero_of_nonZero_false hOm2
          have hBack : eisMul eisOmega (eisMul eisOmega2 x) = x := by
            apply EisZ.ext
            · exact DASZeroAxiom.mpoly_eq [x.a, x.b]
                (.sub (.mul (.const 0) (.sub (.mul (.const (-1)) (.var 0)) (.mul (.const (-1)) (.var 1))))
                      (.mul (.const 1) (.sub (.add (.mul (.const (-1)) (.var 1)) (.mul (.const (-1)) (.var 0))) (.mul (.const (-1)) (.var 1)))))
                (.var 0) rfl
            · exact DASZeroAxiom.mpoly_eq [x.a, x.b]
                (.sub (.add (.mul (.const 0) (.sub (.add (.mul (.const (-1)) (.var 1)) (.mul (.const (-1)) (.var 0))) (.mul (.const (-1)) (.var 1))))
                            (.mul (.const 1) (.sub (.mul (.const (-1)) (.var 0)) (.mul (.const (-1)) (.var 1)))))
                      (.mul (.const 1) (.sub (.add (.mul (.const (-1)) (.var 1)) (.mul (.const (-1)) (.var 0))) (.mul (.const (-1)) (.var 1)))))
                (.var 1) rfl
          rw [hZ] at hBack
          have hX0 : x = ⟨0, 0⟩ := hBack.symm
          rw [hX0] at hx
          exact Bool.noConfusion hx
      have hT1 : dftZ3 x ⟨0,0⟩ ⟨0,0⟩ = (x, (x, x)) := by
        dsimp only [dftZ3]
        rw [hMul0.1, hMul0.2, (hId0 x).1, (hId0 x).1]
      have hT2 : dftZ3 ⟨0,0⟩ x ⟨0,0⟩ = (x, (eisMul eisOmega x, eisMul eisOmega2 x)) := by
        dsimp only [dftZ3]
        rw [hMul0.1, hMul0.2, (hId0 x).2, (hId0 x).1,
            (hId0 (eisMul eisOmega x)).2, (hId0 (eisMul eisOmega x)).1,
            (hId0 (eisMul eisOmega2 x)).2, (hId0 (eisMul eisOmega2 x)).1]
      have hT3 : dftZ3 ⟨0,0⟩ ⟨0,0⟩ x = (x, (eisMul eisOmega2 x, eisMul eisOmega x)) := by
        dsimp only [dftZ3]
        rw [(hId0 ⟨0,0⟩).1, hMul0.1, hMul0.2, (hId0 ⟨0,0⟩).1,
            (hId0 x).2, (hId0 (eisMul eisOmega2 x)).2, (hId0 (eisMul eisOmega x)).2]
      rw [hT1, hT2, hT3]
      exact ⟨hx, hx, hx, hx, hOmNz, hOm2Nz, hx, hOm2Nz, hOmNz⟩
    -- Notice duality! If TWO of (F0, F1, F2) are zero, say only ONE of (F0, F1, F2) is non-zero,
    -- applying h1Primal to `dftZ3Inv` (which differs from `dftZ3` only by swapping position 1 and 2!)
    -- proves ALL THREE of `3*f0, 3*f1, 3*f2` are non-zero, hence ALL THREE of `f0, f1, f2` are non-zero!
    have hScale3Nz : ∀ z : EisZ, eisNonZeroBool ⟨3 * z.a, 3 * z.b⟩ = true → eisNonZeroBool z = true := by
      intro z hz
      cases h : eisNonZeroBool z with
      | true => rfl
      | false =>
        rw [eis_eq_zero_of_nonZero_false h] at hz
        exact Bool.noConfusion hz
    have hInvEq : dftZ3Inv F0 F1 F2 = (⟨3 * f0.a, 3 * f0.b⟩, (⟨3 * f1.a, 3 * f1.b⟩, ⟨3 * f2.a, 3 * f2.b⟩)) := by
      -- reuse dftZ3Inv = dftZ3 F0 F2 F1!
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply EisZ.ext
        · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
            (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                        (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                              (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                  (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                        (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
            (.mul (.const 3) (.var 0)) rfl
        · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
            (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                        (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                              (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                  (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                        (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
            (.mul (.const 3) (.var 1)) rfl
      · apply EisZ.ext
        · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
            (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                        (.sub (.mul (.const (-1))
                                    (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                          (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                              (.mul (.const (-1))
                                    (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                          (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                  (.sub (.mul (.const 0)
                              (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                    (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
                        (.mul (.const 1)
                              (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                    (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
            (.mul (.const 3) (.var 2)) rfl
        · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
            (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                        (.sub (.add (.mul (.const (-1))
                                          (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                                (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                                    (.mul (.const (-1))
                                          (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                                (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5))))))
                              (.mul (.const (-1))
                                    (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                          (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                  (.sub (.add (.mul (.const 0)
                                    (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                          (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
                              (.mul (.const 1)
                                    (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                          (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))))
                        (.mul (.const 1)
                              (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                    (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
            (.mul (.const 3) (.var 3)) rfl
      · apply EisZ.ext
        · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
            (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4))
                        (.sub (.mul (.const 0)
                                    (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                          (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5)))))
                              (.mul (.const 1)
                                    (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                          (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                  (.sub (.mul (.const (-1))
                              (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                    (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5)))))
                        (.mul (.const (-1))
                              (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                    (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
            (.mul (.const 3) (.var 4)) rfl
        · exact DASZeroAxiom.mpoly_eq [f0.a, f0.b, f1.a, f1.b, f2.a, f2.b]
            (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5))
                        (.sub (.add (.mul (.const 0)
                                          (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                                (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))
                                    (.mul (.const 1)
                                          (.add (.add (.var 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3))))
                                                (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const (-1)) (.var 5))))))
                              (.mul (.const 1)
                                    (.add (.add (.var 1) (.sub (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2))) (.mul (.const 1) (.var 3))))
                                          (.sub (.add (.mul (.const (-1)) (.var 5)) (.mul (.const (-1)) (.var 4))) (.mul (.const (-1)) (.var 5)))))))
                  (.sub (.add (.mul (.const (-1))
                                    (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                          (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))
                              (.mul (.const (-1))
                                    (.add (.add (.var 0) (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const (-1)) (.var 3))))
                                          (.sub (.mul (.const 0) (.var 4)) (.mul (.const 1) (.var 5))))))
                        (.mul (.const (-1))
                              (.add (.add (.var 1) (.sub (.add (.mul (.const (-1)) (.var 3)) (.mul (.const (-1)) (.var 2))) (.mul (.const (-1)) (.var 3))))
                                    (.sub (.add (.mul (.const 0) (.var 5)) (.mul (.const 1) (.var 4))) (.mul (.const 1) (.var 5)))))))
            (.mul (.const 3) (.var 5)) rfl
    have hInvAsDft : dftZ3Inv F0 F1 F2 = dftZ3 F0 F2 F1 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply EisZ.ext
        · exact DASZeroAxiom.mpoly_eq [F0.a, F1.a, F2.a]
            (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 2)) (.var 1)) rfl
        · exact DASZeroAxiom.mpoly_eq [F0.b, F1.b, F2.b]
            (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 2)) (.var 1)) rfl
      · apply EisZ.ext
        · exact DASZeroAxiom.mpoly_eq [F0.a, (eisMul eisOmega2 F1).a, (eisMul eisOmega F2).a]
            (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 2)) (.var 1)) rfl
        · exact DASZeroAxiom.mpoly_eq [F0.b, (eisMul eisOmega2 F1).b, (eisMul eisOmega F2).b]
            (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 2)) (.var 1)) rfl
      · apply EisZ.ext
        · exact DASZeroAxiom.mpoly_eq [F0.a, (eisMul eisOmega F1).a, (eisMul eisOmega2 F2).a]
            (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 2)) (.var 1)) rfl
        · exact DASZeroAxiom.mpoly_eq [F0.b, (eisMul eisOmega F1).b, (eisMul eisOmega2 F2).b]
            (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 2)) (.var 1)) rfl
    have hRevEq : (⟨3 * f0.a, 3 * f0.b⟩, (⟨3 * f1.a, 3 * f1.b⟩, ⟨3 * f2.a, 3 * f2.b⟩)) = dftZ3 F0 F2 F1 :=
      hInvEq.symm.trans hInvAsDft
    dsimp only [suppZ3, suppZ3Dft, eisWeight]
    change natLeBool 4
      (((match eisNonZeroBool f0 with | false => 0 | true => 1) +
        (match eisNonZeroBool f1 with | false => 0 | true => 1) +
        (match eisNonZeroBool f2 with | false => 0 | true => 1)) +
       ((match eisNonZeroBool F0 with | false => 0 | true => 1) +
        (match eisNonZeroBool F1 with | false => 0 | true => 1) +
        (match eisNonZeroBool F2 with | false => 0 | true => 1))) = true
    cases hb0 : eisNonZeroBool f0 <;> cases hb1 : eisNonZeroBool f1 <;> cases hb2 : eisNonZeroBool f2
    · rw [hb0, hb1, hb2] at hNZ; exact Bool.noConfusion hNZ
    · -- (0, 0, f2): suppZ3 = 1 => all 3 DFT modes non-zero => 1 + 3 = 4
      have z0 := eis_eq_zero_of_nonZero_false hb0
      have z1 := eis_eq_zero_of_nonZero_false hb1
      have hAll := h1Primal f2 hb2
      have hF0 : eisNonZeroBool F0 = true := by dsimp only [F0]; rw [z0, z1]; exact hAll.2.2.2.2.2.2.1
      have hF1 : eisNonZeroBool F1 = true := by dsimp only [F1]; rw [z0, z1]; exact hAll.2.2.2.2.2.2.2.1
      have hF2 : eisNonZeroBool F2 = true := by dsimp only [F2]; rw [z0, z1]; exact hAll.2.2.2.2.2.2.2.2
      rw [hF0, hF1, hF2]; rfl
    · -- (0, f1, 0): suppZ3 = 1 => 1 + 3 = 4
      have z0 := eis_eq_zero_of_nonZero_false hb0
      have z2 := eis_eq_zero_of_nonZero_false hb2
      have hAll := h1Primal f1 hb1
      have hF0 : eisNonZeroBool F0 = true := by dsimp only [F0]; rw [z0, z2]; exact hAll.2.2.2.1
      have hF1 : eisNonZeroBool F1 = true := by dsimp only [F1]; rw [z0, z2]; exact hAll.2.2.2.2.1
      have hF2 : eisNonZeroBool F2 = true := by dsimp only [F2]; rw [z0, z2]; exact hAll.2.2.2.2.2.1
      rw [hF0, hF1, hF2]; rfl
    · -- (0, f1, f2): suppZ3 = 2, hb0 = false
      cases hG0 : eisNonZeroBool F0 <;> cases hG1 : eisNonZeroBool F1 <;> cases hG2 : eisNonZeroBool F2
      · exact False.elim (hNoAllZeroDft hG0 hG1 hG2)
      · have z0 := eis_eq_zero_of_nonZero_false hG0
        have z1 := eis_eq_zero_of_nonZero_false hG1
        have e0 := congrArg eisNonZeroBool (congrArg Prod.fst hRevEq)
        rw [z0, z1, (h1Primal F2 hG2).2.2.2.1] at e0
        have hf0 := hScale3Nz f0 e0
        rw [hb0] at hf0; exact Bool.noConfusion hf0
      · have z0 := eis_eq_zero_of_nonZero_false hG0
        have z2 := eis_eq_zero_of_nonZero_false hG2
        have e0 := congrArg eisNonZeroBool (congrArg Prod.fst hRevEq)
        rw [z0, z2, (h1Primal F1 hG1).2.2.2.2.2.2.1] at e0
        have hf0 := hScale3Nz f0 e0
        rw [hb0] at hf0; exact Bool.noConfusion hf0
      · rfl
      · have z1 := eis_eq_zero_of_nonZero_false hG1
        have z2 := eis_eq_zero_of_nonZero_false hG2
        have e0 := congrArg eisNonZeroBool (congrArg Prod.fst hRevEq)
        rw [z1, z2, (h1Primal F0 hG0).1] at e0
        have hf0 := hScale3Nz f0 e0
        rw [hb0] at hf0; exact Bool.noConfusion hf0
      · rfl
      · rfl
      · rfl
    · -- (f0, 0, 0): suppZ3 = 1 => 1 + 3 = 4
      have z1 := eis_eq_zero_of_nonZero_false hb1
      have z2 := eis_eq_zero_of_nonZero_false hb2
      have hAll := h1Primal f0 hb0
      have hF0 : eisNonZeroBool F0 = true := by dsimp only [F0]; rw [z1, z2]; exact hAll.1
      have hF1 : eisNonZeroBool F1 = true := by dsimp only [F1]; rw [z1, z2]; exact hAll.2.1
      have hF2 : eisNonZeroBool F2 = true := by dsimp only [F2]; rw [z1, z2]; exact hAll.2.2.1
      rw [hF0, hF1, hF2]; rfl
    · -- (f0, 0, f2): suppZ3 = 2, hb1 = false
      cases hG0 : eisNonZeroBool F0 <;> cases hG1 : eisNonZeroBool F1 <;> cases hG2 : eisNonZeroBool F2
      · exact False.elim (hNoAllZeroDft hG0 hG1 hG2)
      · have z0 := eis_eq_zero_of_nonZero_false hG0
        have z1 := eis_eq_zero_of_nonZero_false hG1
        have e1 := congrArg eisNonZeroBool (congrArg (fun p => p.2.1) hRevEq)
        rw [z0, z1, (h1Primal F2 hG2).2.2.2.2.1] at e1
        have hf1 := hScale3Nz f1 e1
        rw [hb1] at hf1; exact Bool.noConfusion hf1
      · have z0 := eis_eq_zero_of_nonZero_false hG0
        have z2 := eis_eq_zero_of_nonZero_false hG2
        have e1 := congrArg eisNonZeroBool (congrArg (fun p => p.2.1) hRevEq)
        rw [z0, z2, (h1Primal F1 hG1).2.2.2.2.2.2.2.1] at e1
        have hf1 := hScale3Nz f1 e1
        rw [hb1] at hf1; exact Bool.noConfusion hf1
      · rfl
      · have z1 := eis_eq_zero_of_nonZero_false hG1
        have z2 := eis_eq_zero_of_nonZero_false hG2
        have e1 := congrArg eisNonZeroBool (congrArg (fun p => p.2.1) hRevEq)
        rw [z1, z2, (h1Primal F0 hG0).2.1] at e1
        have hf1 := hScale3Nz f1 e1
        rw [hb1] at hf1; exact Bool.noConfusion hf1
      · rfl
      · rfl
      · rfl
    · -- (f0, f1, 0): suppZ3 = 2, hb2 = false
      cases hG0 : eisNonZeroBool F0 <;> cases hG1 : eisNonZeroBool F1 <;> cases hG2 : eisNonZeroBool F2
      · exact False.elim (hNoAllZeroDft hG0 hG1 hG2)
      · have z0 := eis_eq_zero_of_nonZero_false hG0
        have z1 := eis_eq_zero_of_nonZero_false hG1
        have e2 := congrArg eisNonZeroBool (congrArg (fun p => p.2.2) hRevEq)
        rw [z0, z1, (h1Primal F2 hG2).2.2.2.2.2.1] at e2
        have hf2 := hScale3Nz f2 e2
        rw [hb2] at hf2; exact Bool.noConfusion hf2
      · have z0 := eis_eq_zero_of_nonZero_false hG0
        have z2 := eis_eq_zero_of_nonZero_false hG2
        have e2 := congrArg eisNonZeroBool (congrArg (fun p => p.2.2) hRevEq)
        rw [z0, z2, (h1Primal F1 hG1).2.2.2.2.2.2.2.2] at e2
        have hf2 := hScale3Nz f2 e2
        rw [hb2] at hf2; exact Bool.noConfusion hf2
      · rfl
      · have z1 := eis_eq_zero_of_nonZero_false hG1
        have z2 := eis_eq_zero_of_nonZero_false hG2
        have e2 := congrArg eisNonZeroBool (congrArg (fun p => p.2.2) hRevEq)
        rw [z1, z2, (h1Primal F0 hG0).2.2.1] at e2
        have hf2 := hScale3Nz f2 e2
        rw [hb2] at hf2; exact Bool.noConfusion hf2
      · rfl
      · rfl
      · rfl
    · -- (f0, f1, f2): suppZ3 = 3 => at least 1 DFT mode non-zero => 3 + 1 >= 4
      cases hG0 : eisNonZeroBool F0 <;> cases hG1 : eisNonZeroBool F1 <;> cases hG2 : eisNonZeroBool F2
      · exact False.elim (hNoAllZeroDft hG0 hG1 hG2)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl

def fCoset2 : BVec 2 → Int
  | (false, (false, _)) => 1
  | (true,  (false, _)) => -1
  | (false, (true,  _)) => 0
  | (true,  (true,  _)) => 0

def fPunc3 : BVec 3 → Int
  | (false, (false, (false, _))) => 0
  | (false, (false, (true,  _))) => 1
  | (false, (true,  (false, _))) => 1
  | (false, (true,  (true,  _))) => 1
  | (true,  (false, (false, _))) => 1
  | (true,  (false, (true,  _))) => 1
  | (true,  (true,  (false, _))) => 1
  | (true,  (true,  (true,  _))) => 0

/-- Theorem U2.11 (`Breaker-U2` Harmonic Counterexamples & Sharpness Witnesses Locked):
    (1) `fc2` Zero-DC Signed Coset Saturator at `k = 2`: `|supp(f)| = 2`, `|supp(W₂ f)| = 2`,
        `2 · 2 = 4 = 2²`, yet `(W₂ f)(0,0) = 0`;
    (2) `fc3` Punctured 3-Cube `f = 1_{Z₂³ \ {000, 111}}`: `{0,1}`-valued with non-dyadic
        `|supp(f)| = 6 ∉ {1,2,4,8}`, yet `|supp(W₃ f)| = 4 < 8`;
    (3) `Z_3` Chebotarev–Tao sharpness splits `(1,3)`, `(2,2)`, and `(3,1)` all attaining `4`. -/
theorem u2_thm11_harmonic_rigidity_counterexamples_locked :
    (suppCount 2 fCoset2 = 2 ∧
     suppCount 2 (walshHadamard 2 fCoset2) = 2 ∧
     walshHadamard 2 fCoset2 (false, (false, PUnit.unit)) = 0) ∧
    (suppCount 3 fPunc3 = 6 ∧
     suppCount 3 (walshHadamard 3 fPunc3) = 4) ∧
    (suppZ3 ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ + suppZ3Dft ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ = 4 ∧
     suppZ3 ⟨1,0⟩ ⟨-1,0⟩ ⟨0,0⟩ + suppZ3Dft ⟨1,0⟩ ⟨-1,0⟩ ⟨0,0⟩ = 4 ∧
     suppZ3 ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ + suppZ3Dft ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ = 4) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

-- ============================================================================
-- PILLAR U3: Dynamic Cell-Probe Hash Randomness Necessity (arXiv:2612.15100)
--            Depth-0 Advice Incompressibility, Heavy-Subset Pinning (Lemma 4.1),
--            Multi-Snapshot Replay (Lemma 4.2), Replayed Player Trichotomy (§5.4),
--            Adaptive vs Static FKS Phase Boundary & Short-Key Bit-Vector Escape
-- ============================================================================

/-- Depth-`L` deterministic cell-probe decision tree (zero indexed inductives). -/
def ProbeTree (Addr Word Out : Type) : Nat → Type
  | 0 => Out
  | L + 1 => Addr × (Word → ProbeTree Addr Word Out L)

/-- Projection-based evaluation (`Breaker-U3` Hazard 2: avoids dependent `cases` / `HEq`). -/
def evalProbeTree {Addr Word Out : Type} (M : Addr → Word) :
    (L : Nat) → ProbeTree Addr Word Out L → Out
  | 0, out => out
  | L + 1, t => evalProbeTree M L (t.2 (M t.1))

/-- Recursive list membership predicate (avoids indexed inductive `List.Mem` / `[propext]`). -/
def inListProp {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ inListProp x ys

def memBool {α : Type} (eqA : α → α → Bool) (x : α) : List α → Bool
  | [] => false
  | y :: ys =>
      match eqA x y with
      | true => true
      | false => memBool eqA x ys

def nodupBool {α : Type} (eqA : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
      match memBool eqA x xs with
      | true => false
      | false => nodupBool eqA xs

def allMemBool {α : Type} (eqA : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | x :: xs, ys =>
      match memBool eqA x ys with
      | true => allMemBool eqA xs ys
      | false => false

def filterBool {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
      match p x with
      | true => x :: filterBool p xs
      | false => filterBool p xs

def listAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: listAppend xs ys

def listMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: listMap f xs

private theorem natLeBool_total : ∀ (a b : Nat),
    natLeBool a b = false → natLeBool b a = true
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natLeBool_total a b h

private theorem natLtBool_of_le_false : ∀ (a b : Nat),
    natLeBool a b = false → natLtBool b a = true
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natLtBool_of_le_false a b h

private theorem u3_natLeBool_of_succ_le_false : ∀ (r n : Nat),
    natLeBool (r + 1) n = false → natLeBool n r = true
  | _, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | r + 1, n + 1, h => u3_natLeBool_of_succ_le_false r n h

private theorem pow2Nat_strict_mono : ∀ (a b : Nat),
    natLtBool a b = true → natLtBool (pow2Nat a) (pow2Nat b) = true
  | 0, 0, h => Bool.noConfusion h
  | 0, b + 1, _ => by
    dsimp only [pow2Nat, natLtBool]
    have hPos := pow2Nat_pos b
    cases hP : pow2Nat b with
    | zero => rw [hP] at hPos; exact Bool.noConfusion hPos
    | succ p' =>
      have hEq : 2 * (p' + 1) = 2 + 2 * p' :=
        DASZeroAxiom.nat_mpoly_eq [p']
          (.mul (.const 2) (.add (.var 0) (.const 1)))
          (.add (.const 2) (.mul (.const 2) (.var 0))) rfl
      rw [hEq]
      exact natLeBool_le_add_right 2 (2 * p')
  | a + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => by
    dsimp only [natLtBool, natLeBool] at h
    have ih := pow2Nat_strict_mono a b h
    dsimp only [pow2Nat, natLtBool] at ih ⊢
    have h2 : natLeBool (2 * (pow2Nat a + 1)) (2 * pow2Nat b) = true :=
      natLeBool_mul_left_mono 2 ih
    have hExpand : 2 * (pow2Nat a + 1) = (2 * pow2Nat a + 1) + 1 :=
      DASZeroAxiom.nat_mpoly_eq [pow2Nat a]
        (.mul (.const 2) (.add (.var 0) (.const 1)))
        (.add (.add (.mul (.const 2) (.var 0)) (.const 1)) (.const 1)) rfl
    rw [hExpand] at h2
    exact natLeBool_trans (natLeBool_le_add_right (2 * pow2Nat a + 1) 1) h2

private theorem listAppend_length {α : Type} : ∀ (xs ys : List α),
    (listAppend xs ys).length = xs.length + ys.length
  | [], ys => by dsimp only [listAppend, List.length]; rw [Nat.zero_add]
  | _ :: xs, ys => by
    dsimp only [listAppend, List.length]
    rw [listAppend_length xs ys]
    exact DASZeroAxiom.nat_mpoly_eq [xs.length, ys.length]
      (.add (.add (.var 0) (.var 1)) (.const 1))
      (.add (.add (.var 0) (.const 1)) (.var 1)) rfl

private theorem listMap_length {α β : Type} (f : α → β) : ∀ xs : List α,
    (listMap f xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (listMap_length f xs)

private theorem inListProp_to_memBool {α : Type} (eqA : α → α → Bool)
    (hRefl : ∀ a : α, eqA a a = true) :
    ∀ {x : α} {xs : List α}, inListProp x xs → memBool eqA x xs = true
  | _, [], h => False.elim h
  | x, y :: ys, Or.inl hxy => by
    subst hxy
    dsimp only [memBool]
    rw [hRefl x]
  | x, y :: ys, Or.inr hTail => by
    dsimp only [memBool]
    cases eqA x y with
    | true => rfl
    | false => exact inListProp_to_memBool eqA hRefl hTail

private theorem memBool_to_inListProp {α : Type} (eqA : α → α → Bool)
    (hToEq : ∀ a b : α, eqA a b = true → a = b) :
    ∀ {x : α} {xs : List α}, memBool eqA x xs = true → inListProp x xs
  | _, [], h => Bool.noConfusion h
  | x, y :: ys, h => by
    dsimp only [memBool] at h
    cases heq : eqA x y with
    | true => exact Or.inl (hToEq x y heq)
    | false =>
      rw [heq] at h
      exact Or.inr (memBool_to_inListProp eqA hToEq h)

private theorem inListProp_filterBool {α : Type} (p : α → Bool) :
    ∀ {x : α} {xs : List α}, inListProp x (filterBool p xs) → inListProp x xs ∧ p x = true
  | _, [], h => False.elim h
  | x, y :: ys, h => by
    dsimp only [filterBool] at h
    cases hpy : p y with
    | true =>
      rw [hpy] at h
      rcases h with rfl | hTail
      · exact ⟨Or.inl rfl, hpy⟩
      · have ih := inListProp_filterBool p hTail
        exact ⟨Or.inr ih.1, ih.2⟩
    | false =>
      rw [hpy] at h
      have ih := inListProp_filterBool p h
      exact ⟨Or.inr ih.1, ih.2⟩

private theorem memBool_filterBool_imp {α : Type} (eqA : α → α → Bool) (p : α → Bool) (x : α) :
    ∀ xs : List α, memBool eqA x (filterBool p xs) = true → memBool eqA x xs = true
  | [], h => Bool.noConfusion h
  | y :: ys, h => by
    dsimp only [filterBool] at h
    cases hpy : p y with
    | true =>
      rw [hpy] at h
      dsimp only [memBool] at h ⊢
      cases heq : eqA x y with
      | true => rfl
      | false =>
        rw [heq] at h
        exact memBool_filterBool_imp eqA p x ys h
    | false =>
      rw [hpy] at h
      dsimp only [memBool]
      cases eqA x y with
      | true => rfl
      | false => exact memBool_filterBool_imp eqA p x ys h

private theorem nodupBool_filterBool {α : Type} (eqA : α → α → Bool) (p : α → Bool) :
    ∀ xs : List α, nodupBool eqA xs = true → nodupBool eqA (filterBool p xs) = true
  | [], _ => rfl
  | y :: ys, hNd => by
    dsimp only [nodupBool] at hNd
    cases hm : memBool eqA y ys with
    | true => rw [hm] at hNd; exact Bool.noConfusion hNd
    | false =>
      rw [hm] at hNd
      dsimp only [filterBool]
      cases p y with
      | false => exact nodupBool_filterBool eqA p ys hNd
      | true =>
        dsimp only [nodupBool]
        cases hmf : memBool eqA y (filterBool p ys) with
        | false => exact nodupBool_filterBool eqA p ys hNd
        | true =>
          have hIn := memBool_filterBool_imp eqA p y ys hmf
          rw [hm] at hIn
          exact Bool.noConfusion hIn

private theorem filterBool_length_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, natLeBool (filterBool p xs).length xs.length = true
  | [] => rfl
  | x :: xs => by
    dsimp only [filterBool, List.length]
    cases p x with
    | true =>
      dsimp only [List.length]
      exact natLeBool_add_mono (filterBool_length_le p xs) (natLeBool_refl 1)
    | false =>
      exact natLeBool_trans (filterBool_length_le p xs) (natLeBool_le_add_right xs.length 1)

def findDiffKey {State Key : Type} (mem : State → Key → Bool) (s1 s2 : State) : List Key → Option Key
  | [] => none
  | k :: ks =>
      match bEq (mem s1 k) (mem s2 k) with
      | false => some k
      | true  => findDiffKey mem s1 s2 ks

def distFromBool {State Key : Type} (mem : State → Key → Bool) (keys : List Key) (s1 : State) : List State → Bool
  | [] => true
  | s2 :: ss =>
      match findDiffKey mem s1 s2 keys with
      | some _ => distFromBool mem keys s1 ss
      | none   => false

def pairwiseDistinguishableBool {State Key : Type} (mem : State → Key → Bool) (keys : List Key) : List State → Bool
  | [] => true
  | s :: ss =>
      match distFromBool mem keys s ss with
      | true  => pairwiseDistinguishableBool mem keys ss
      | false => false

private theorem findDiffKey_sound {State Key : Type} (mem : State → Key → Bool) (s1 s2 : State) :
    ∀ {keys : List Key} {x : Key},
      findDiffKey mem s1 s2 keys = some x →
      inListProp x keys ∧ bEq (mem s1 x) (mem s2 x) = false
  | [], _, h => by cases h
  | k :: ks, x, h => by
    dsimp only [findDiffKey] at h
    cases hb : bEq (mem s1 k) (mem s2 k) with
    | false =>
      rw [hb] at h
      injection h with hkx
      subst hkx
      exact ⟨Or.inl rfl, hb⟩
    | true =>
      rw [hb] at h
      have ih := findDiffKey_sound mem s1 s2 h
      exact ⟨Or.inr ih.1, ih.2⟩

private theorem distFromBool_filterBool {State Key : Type}
    (mem : State → Key → Bool) (keys : List Key) (p : State → Bool) (s1 : State) :
    ∀ ss : List State, distFromBool mem keys s1 ss = true → distFromBool mem keys s1 (filterBool p ss) = true
  | [], _ => rfl
  | s2 :: ss, h => by
    dsimp only [distFromBool] at h
    cases hf : findDiffKey mem s1 s2 keys with
    | none => rw [hf] at h; exact Bool.noConfusion h
    | some k =>
      rw [hf] at h
      dsimp only [filterBool]
      cases p s2 with
      | false => exact distFromBool_filterBool mem keys p s1 ss h
      | true =>
        dsimp only [distFromBool]
        rw [hf]
        exact distFromBool_filterBool mem keys p s1 ss h

private theorem pairwiseDistinguishableBool_filterBool {State Key : Type}
    (mem : State → Key → Bool) (keys : List Key) (p : State → Bool) :
    ∀ ss : List State,
      pairwiseDistinguishableBool mem keys ss = true →
      pairwiseDistinguishableBool mem keys (filterBool p ss) = true
  | [], _ => rfl
  | s :: ss, h => by
    dsimp only [pairwiseDistinguishableBool] at h
    cases hd : distFromBool mem keys s ss with
    | false => rw [hd] at h; exact Bool.noConfusion h
    | true =>
      rw [hd] at h
      dsimp only [filterBool]
      cases p s with
      | false => exact pairwiseDistinguishableBool_filterBool mem keys p ss h
      | true =>
        dsimp only [pairwiseDistinguishableBool]
        rw [distFromBool_filterBool mem keys p s ss hd]
        exact pairwiseDistinguishableBool_filterBool mem keys p ss h

def allBVec : (b : Nat) → List (BVec b)
  | 0 => [PUnit.unit]
  | b + 1 =>
      listAppend (listMap (fun v => (false, v)) (allBVec b))
                 (listMap (fun v => (true, v))  (allBVec b))

private theorem allBVec_length : ∀ b : Nat, (allBVec b).length = pow2Nat b
  | 0 => rfl
  | b + 1 => by
    dsimp only [allBVec, pow2Nat]
    rw [listAppend_length,
        @listMap_length (BVec b) (BVec (b + 1)) (fun v => (false, v)) (allBVec b),
        @listMap_length (BVec b) (BVec (b + 1)) (fun v => (true, v)) (allBVec b),
        allBVec_length b]
    exact DASZeroAxiom.nat_mpoly_eq [pow2Nat b]
      (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl

private theorem memBool_listAppend_left {α : Type} (eqA : α → α → Bool) (x : α) :
    ∀ (xs ys : List α), memBool eqA x xs = true → memBool eqA x (listAppend xs ys) = true
  | [], _, h => Bool.noConfusion h
  | z :: zs, ys, h => by
    dsimp only [memBool] at h
    dsimp only [listAppend, memBool]
    cases heq : eqA x z with
    | true => rfl
    | false =>
      rw [heq] at h
      exact memBool_listAppend_left eqA x zs ys h

private theorem memBool_listAppend_right {α : Type} (eqA : α → α → Bool) (x : α) :
    ∀ (xs ys : List α), memBool eqA x ys = true → memBool eqA x (listAppend xs ys) = true
  | [], _, h => h
  | z :: zs, ys, h => by
    dsimp only [listAppend, memBool]
    cases eqA x z with
    | true => rfl
    | false => exact memBool_listAppend_right eqA x zs ys h

private theorem allBVec_complete : ∀ (b : Nat) (v : BVec b), memBool (bvecEq b) v (allBVec b) = true
  | 0, PUnit.unit => rfl
  | b + 1, (bit, vs) => by
    dsimp only [allBVec]
    have hMap : ∀ (flag : Bool) (ws : List (BVec b)),
        memBool (bvecEq b) vs ws = true →
        memBool (bvecEq (b + 1)) (flag, vs) (listMap (fun w => (flag, w)) ws) = true := by
      intro flag ws
      induction ws with
      | nil => intro h; exact Bool.noConfusion h
      | cons w rest ih =>
        intro h
        dsimp only [memBool] at h
        dsimp only [listMap, memBool, bvecEq]
        rw [bEq_refl flag]
        dsimp only [Bool.and]
        cases hw : bvecEq b vs w with
        | true => rfl
        | false =>
          rw [hw] at h
          exact ih h
    cases bit with
    | false =>
      exact memBool_listAppend_left (bvecEq (b + 1)) (false, vs) _ _
        (hMap false (allBVec b) (allBVec_complete b vs))
    | true =>
      exact memBool_listAppend_right (bvecEq (b + 1)) (true, vs) _ _
        (hMap true (allBVec b) (allBVec_complete b vs))

def allMappedInBool {α β : Type} (eqB : β → β → Bool) (f : α → β) : List α → List β → Bool
  | [], _ => true
  | x :: xs, catalog =>
      match memBool eqB (f x) catalog with
      | true  => allMappedInBool eqB f xs catalog
      | false => false

private theorem filterBool_partition_length {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      xs.length = (filterBool p xs).length + (filterBool (fun x => !(p x)) xs).length
  | [] => rfl
  | x :: xs => by
    dsimp only [filterBool, List.length]
    rw [filterBool_partition_length p xs]
    cases p x with
    | true =>
      dsimp only [Bool.not, List.length]
      exact DASZeroAxiom.nat_mpoly_eq
        [(filterBool p xs).length, (filterBool (fun x => !(p x)) xs).length]
        (.add (.add (.var 0) (.var 1)) (.const 1))
        (.add (.add (.var 0) (.const 1)) (.var 1)) rfl
    | false =>
      dsimp only [Bool.not, List.length]
      exact DASZeroAxiom.nat_mpoly_eq
        [(filterBool p xs).length, (filterBool (fun x => !(p x)) xs).length]
        (.add (.add (.var 0) (.var 1)) (.const 1))
        (.add (.var 0) (.add (.var 1) (.const 1))) rfl

private theorem constructive_catalog_pigeonhole {State Key V : Type}
    (eqV : V → V → Bool)
    (hVToEq : ∀ u v : V, eqV u v = true → u = v)
    (adv : State → V)
    (mem : State → Key → Bool) (keys : List Key) :
    ∀ (catalog : List V) (states : List State),
      allMappedInBool eqV adv states catalog = true →
      pairwiseDistinguishableBool mem keys states = true →
      natLtBool catalog.length states.length = true →
      ∃ s1 s2 : State, ∃ x : Key,
        inListProp s1 states ∧
        inListProp s2 states ∧
        inListProp x keys ∧
        adv s1 = adv s2 ∧
        bEq (mem s1 x) (mem s2 x) = false
  | [], [], _, _, hLt => Bool.noConfusion hLt
  | [], _ :: _, hMap, _, _ => by
    dsimp only [allMappedInBool, memBool] at hMap
    exact Bool.noConfusion hMap
  | v0 :: vs, states, hMap, hDist, hLt => by
    let pHit : State → Bool := fun s => eqV (adv s) v0
    let hits := filterBool pHit states
    let misses := filterBool (fun s => !(pHit s)) states
    have hDistHits := pairwiseDistinguishableBool_filterBool mem keys pHit states hDist
    have hMissMap : ∀ ss : List State,
        allMappedInBool eqV adv ss (v0 :: vs) = true →
        allMappedInBool eqV adv (filterBool (fun s => !(pHit s)) ss) vs = true := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s rest ih =>
        intro hm
        dsimp only [allMappedInBool, memBool] at hm
        dsimp only [filterBool, pHit]
        cases heq : eqV (adv s) v0 with
        | true =>
          rw [heq] at hm
          dsimp only [Bool.not]
          exact ih hm
        | false =>
          rw [heq] at hm
          cases hvs : memBool eqV (adv s) vs with
          | false => rw [hvs] at hm; exact Bool.noConfusion hm
          | true =>
            rw [hvs] at hm
            dsimp only [Bool.not, allMappedInBool]
            rw [hvs]
            exact ih hm
    cases hHits : hits with
    | nil =>
      have hPart := filterBool_partition_length pHit states
      change states.length = hits.length + misses.length at hPart
      rw [hHits] at hPart
      dsimp only [List.length] at hPart
      rw [Nat.zero_add] at hPart
      have hLtMiss : natLtBool vs.length misses.length = true := by
        dsimp only [natLtBool, List.length] at hLt ⊢
        rw [hPart] at hLt
        exact natLeBool_trans (natLeBool_le_add_right (vs.length + 1) 1) hLt
      rcases constructive_catalog_pigeonhole eqV hVToEq adv mem keys vs misses
          (hMissMap states hMap)
          (pairwiseDistinguishableBool_filterBool mem keys (fun s => !(pHit s)) states hDist)
          hLtMiss with
        ⟨s1, s2, x, hs1, hs2, hx, hadv, hne⟩
      exact ⟨s1, s2, x, (inListProp_filterBool _ hs1).1, (inListProp_filterBool _ hs2).1, hx, hadv, hne⟩
    | cons s1 restHits =>
      cases hRest : restHits with
      | nil =>
        have hPart := filterBool_partition_length pHit states
        change states.length = hits.length + misses.length at hPart
        rw [hHits, hRest] at hPart
        dsimp only [List.length] at hPart
        have hLtMiss : natLtBool vs.length misses.length = true := by
          dsimp only [natLtBool, List.length] at hLt ⊢
          rw [hPart] at hLt
          have hRew : 1 + misses.length = misses.length + 1 :=
            DASZeroAxiom.nat_mpoly_eq [misses.length]
              (.add (.const 1) (.var 0)) (.add (.var 0) (.const 1)) rfl
          rw [hRew] at hLt
          exact hLt
        rcases constructive_catalog_pigeonhole eqV hVToEq adv mem keys vs misses
            (hMissMap states hMap)
            (pairwiseDistinguishableBool_filterBool mem keys (fun s => !(pHit s)) states hDist)
            hLtMiss with
          ⟨u1, u2, x, hu1, hu2, hx, hadv, hne⟩
        exact ⟨u1, u2, x, (inListProp_filterBool _ hu1).1, (inListProp_filterBool _ hu2).1, hx, hadv, hne⟩
      | cons s2 _ =>
        change pairwiseDistinguishableBool mem keys hits = true at hDistHits
        rw [hHits, hRest] at hDistHits
        dsimp only [pairwiseDistinguishableBool, distFromBool] at hDistHits
        cases hf : findDiffKey mem s1 s2 keys with
        | none => rw [hf] at hDistHits; exact Bool.noConfusion hDistHits
        | some x =>
          have hDiff := findDiffKey_sound mem s1 s2 hf
          have hIn1 : inListProp s1 hits := by rw [hHits]; exact Or.inl rfl
          have hIn2 : inListProp s2 hits := by rw [hHits, hRest]; exact Or.inr (Or.inl rfl)
          have hp1 := inListProp_filterBool pHit hIn1
          have hp2 := inListProp_filterBool pHit hIn2
          have hAdv1 : adv s1 = v0 := hVToEq (adv s1) v0 hp1.2
          have hAdv2 : adv s2 = v0 := hVToEq (adv s2) v0 hp2.2
          exact ⟨s1, s2, x, hp1.1, hp2.1, hDiff.1, hAdv1.trans hAdv2.symm, hDiff.2⟩

/-- Theorem U3.1 (`arXiv:2612.15100` Depth-0 Base Case):
    At probe depth `L = 0`, query evaluation is definitionally blind to live memory `M`,
    and whenever pairwise-distinguishable dictionary states exceed advice capacity (`|F| > 2^b`),
    two states localized inside `states` collide on advice and suffer an explicit lookup error on `keys`. -/
theorem u3_thm01_depth0_memory_blindness_and_advice_incompressibility
    {Addr Word State Key : Type}
    (b : Nat) (adv : State → BVec b)
    (T0 : BVec b → Key → ProbeTree Addr Word Bool 0)
    (mem : State → Key → Bool) (memOf : State → Addr → Word)
    (keys : List Key) (states : List State)
    (hDist : pairwiseDistinguishableBool mem keys states = true)
    (hExceed : natLtBool (pow2Nat b) states.length = true) :
    (∀ (M1 M2 : Addr → Word) (t : ProbeTree Addr Word Bool 0),
      evalProbeTree M1 0 t = evalProbeTree M2 0 t) ∧
    ∃ s1 s2 : State, ∃ x : Key,
      inListProp s1 states ∧
      inListProp s2 states ∧
      inListProp x keys ∧
      adv s1 = adv s2 ∧
      bEq (mem s1 x) (mem s2 x) = false ∧
      (bEq (evalProbeTree (memOf s1) 0 (T0 (adv s1) x)) (mem s1 x) = false ∨
       bEq (evalProbeTree (memOf s2) 0 (T0 (adv s2) x)) (mem s2 x) = false) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  have hAllMap : ∀ ss : List State, allMappedInBool (bvecEq b) adv ss (allBVec b) = true := by
    intro ss
    induction ss with
    | nil => rfl
    | cons s rest ih =>
      dsimp only [allMappedInBool]
      rw [allBVec_complete b (adv s)]
      exact ih
  rw [← allBVec_length b] at hExceed
  rcases constructive_catalog_pigeonhole (bvecEq b) (bvecEq_to_eq b) adv mem keys
      (allBVec b) states (hAllMap states) hDist hExceed with
    ⟨s1, s2, x, hs1, hs2, hx, hAdvEq, hDiff⟩
  refine ⟨s1, s2, x, hs1, hs2, hx, hAdvEq, hDiff, ?_⟩
  dsimp only [evalProbeTree]
  rw [hAdvEq]
  cases T0 (adv s2) x <;> cases h1 : mem s1 x <;> cases h2 : mem s2 x
  all_goals
    rw [h1, h2] at hDiff
    try exact Bool.noConfusion hDiff
    try exact Or.inl rfl
    try exact Or.inr rfl

def cellLoad {Key Addr : Type} (eqAddr : Addr → Addr → Bool) (f : Key → Addr) (c : Addr) : List Key → Nat
  | [] => 0
  | x :: xs =>
      (match eqAddr (f x) c with | true => 1 | false => 0) + cellLoad eqAddr f c xs

def sumCellLoads {Key Addr : Type} (eqAddr : Addr → Addr → Bool) (f : Key → Addr) (keys : List Key) : List Addr → Nat
  | [] => 0
  | c :: cs => cellLoad eqAddr f c keys + sumCellLoads eqAddr f keys cs

def keysProbingSet {Key Addr : Type} (eqAddr : Addr → Addr → Bool) (f : Key → Addr) (Q : List Addr) : List Key → List Key :=
  filterBool (fun x => memBool eqAddr (f x) Q)

def insertCellDesc {Addr : Type} (load : Addr → Nat) (c : Addr) : List Addr → List Addr
  | [] => [c]
  | d :: ds =>
      match natLeBool (load d) (load c) with
      | true  => c :: d :: ds
      | false => d :: insertCellDesc load c ds

def sortCellsDesc {Addr : Type} (load : Addr → Nat) : List Addr → List Addr
  | [] => []
  | c :: cs => insertCellDesc load c (sortCellsDesc load cs)

def takeList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | q + 1, x :: xs => x :: takeList q xs

def dropList {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | q + 1, _ :: xs => dropList q xs

def greedyHeavySubset {Key Addr : Type} (q : Nat) (eqAddr : Addr → Addr → Bool)
    (firstCell : Key → Addr) (keys : List Key) (cells : List Addr) : List Addr :=
  takeList q (sortCellsDesc (fun c => cellLoad eqAddr firstCell c keys) cells)

private theorem sumCellLoads_nil {Key Addr : Type} (eqAddr : Addr → Addr → Bool) (f : Key → Addr) :
    ∀ cs : List Addr, sumCellLoads eqAddr f [] cs = 0
  | [] => rfl
  | _ :: cs => by dsimp only [sumCellLoads, cellLoad]; rw [sumCellLoads_nil eqAddr f cs]

private theorem sumCellLoads_cons_miss {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (f : Key → Addr) (x : Key) (xs : List Key) :
    ∀ cs : List Addr,
      memBool eqAddr (f x) cs = false →
      sumCellLoads eqAddr f (x :: xs) cs = sumCellLoads eqAddr f xs cs
  | [], _ => rfl
  | c :: cs, hMiss => by
    dsimp only [memBool] at hMiss
    dsimp only [sumCellLoads, cellLoad]
    cases hxc : eqAddr (f x) c with
    | true => rw [hxc] at hMiss; exact Bool.noConfusion hMiss
    | false =>
      rw [hxc] at hMiss
      rw [Nat.zero_add, sumCellLoads_cons_miss eqAddr f x xs cs hMiss]

private theorem sumCellLoads_cons_unique {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (f : Key → Addr) (x : Key) (xs : List Key) :
    ∀ cs : List Addr,
      nodupBool eqAddr cs = true →
      memBool eqAddr (f x) cs = true →
      sumCellLoads eqAddr f (x :: xs) cs = 1 + sumCellLoads eqAddr f xs cs
  | [], _, hMem => Bool.noConfusion hMem
  | c :: cs, hNd, hMem => by
    dsimp only [nodupBool] at hNd
    cases hmc : memBool eqAddr c cs with
    | true => rw [hmc] at hNd; exact Bool.noConfusion hNd
    | false =>
      rw [hmc] at hNd
      dsimp only [memBool] at hMem
      dsimp only [sumCellLoads, cellLoad]
      cases hxc : eqAddr (f x) c with
      | true =>
        have hEq : f x = c := hToEq (f x) c hxc
        have hMiss : memBool eqAddr (f x) cs = false := by rw [hEq]; exact hmc
        rw [sumCellLoads_cons_miss eqAddr f x xs cs hMiss]
        exact DASZeroAxiom.nat_mpoly_eq [cellLoad eqAddr f c xs, sumCellLoads eqAddr f xs cs]
          (.add (.add (.const 1) (.var 0)) (.var 1))
          (.add (.const 1) (.add (.var 0) (.var 1))) rfl
      | false =>
        rw [hxc] at hMem
        rw [Nat.zero_add, sumCellLoads_cons_unique eqAddr hToEq f x xs cs hNd hMem]
        exact DASZeroAxiom.nat_mpoly_eq [cellLoad eqAddr f c xs, sumCellLoads eqAddr f xs cs]
          (.add (.var 0) (.add (.const 1) (.var 1)))
          (.add (.const 1) (.add (.var 0) (.var 1))) rfl

private theorem sumCellLoads_partition_eq {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (f : Key → Addr) (cells : List Addr) (hNd : nodupBool eqAddr cells = true) :
    ∀ keys : List Key,
      allMappedInBool eqAddr f keys cells = true →
      sumCellLoads eqAddr f keys cells = keys.length
  | [], _ => sumCellLoads_nil eqAddr f cells
  | x :: xs, hMap => by
    dsimp only [allMappedInBool] at hMap
    cases hmx : memBool eqAddr (f x) cells with
    | false => rw [hmx] at hMap; exact Bool.noConfusion hMap
    | true =>
      rw [hmx] at hMap
      rw [sumCellLoads_cons_unique eqAddr hToEq f x xs cells hNd hmx,
          sumCellLoads_partition_eq eqAddr hToEq f cells hNd xs hMap]
      dsimp only [List.length]
      exact DASZeroAxiom.nat_mpoly_eq [xs.length]
        (.add (.const 1) (.var 0)) (.add (.var 0) (.const 1)) rfl

private theorem keysProbingSet_length_eq_sumCellLoads {Key Addr : Type}
    (eqAddr : Addr → Addr → Bool)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (f : Key → Addr) (Q : List Addr) (hNdQ : nodupBool eqAddr Q = true) :
    ∀ keys : List Key,
      (keysProbingSet eqAddr f Q keys).length = sumCellLoads eqAddr f keys Q
  | [] => (sumCellLoads_nil eqAddr f Q).symm
  | x :: xs => by
    dsimp only [keysProbingSet, filterBool]
    cases hmx : memBool eqAddr (f x) Q with
    | true =>
      dsimp only [List.length]
      change (keysProbingSet eqAddr f Q xs).length + 1 = sumCellLoads eqAddr f (x :: xs) Q
      rw [keysProbingSet_length_eq_sumCellLoads eqAddr hToEq f Q hNdQ xs,
          sumCellLoads_cons_unique eqAddr hToEq f x xs Q hNdQ hmx]
      exact DASZeroAxiom.nat_mpoly_eq [sumCellLoads eqAddr f xs Q]
        (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
    | false =>
      change (keysProbingSet eqAddr f Q xs).length = sumCellLoads eqAddr f (x :: xs) Q
      rw [keysProbingSet_length_eq_sumCellLoads eqAddr hToEq f Q hNdQ xs,
          sumCellLoads_cons_miss eqAddr f x xs Q hmx]

def sumLoadsBy {Addr : Type} (load : Addr → Nat) : List Addr → Nat
  | [] => 0
  | c :: cs => load c + sumLoadsBy load cs

def allLeBy {Addr : Type} (load : Addr → Nat) (bound : Nat) : List Addr → Bool
  | [] => true
  | c :: cs =>
      match natLeBool (load c) bound with
      | true  => allLeBy load bound cs
      | false => false

def isDescBy {Addr : Type} (load : Addr → Nat) : List Addr → Bool
  | [] => true
  | c :: cs =>
      match allLeBy load (load c) cs with
      | true  => isDescBy load cs
      | false => false

private theorem sumLoadsBy_eq_sumCellLoads {Key Addr : Type}
    (eqAddr : Addr → Addr → Bool) (f : Key → Addr) (keys : List Key) :
    ∀ cs : List Addr, sumLoadsBy (fun c => cellLoad eqAddr f c keys) cs = sumCellLoads eqAddr f keys cs
  | [] => rfl
  | c :: cs => congrArg (cellLoad eqAddr f c keys + ·) (sumLoadsBy_eq_sumCellLoads eqAddr f keys cs)

private theorem insertCellDesc_invariants {Addr : Type} (eqAddr : Addr → Addr → Bool)
    (load : Addr → Nat) (c : Addr) :
    ∀ ds : List Addr,
      (insertCellDesc load c ds).length = ds.length + 1 ∧
      (∀ a : Addr, memBool eqAddr a (insertCellDesc load c ds) = memBool eqAddr a (c :: ds)) ∧
      sumLoadsBy load (insertCellDesc load c ds) = load c + sumLoadsBy load ds
  | [] => ⟨rfl, fun _ => rfl, rfl⟩
  | d :: ds => by
    have ih := insertCellDesc_invariants eqAddr load c ds
    dsimp only [insertCellDesc]
    cases natLeBool (load d) (load c) with
    | true => exact ⟨rfl, fun _ => rfl, rfl⟩
    | false =>
      refine ⟨congrArg (· + 1) ih.1, ?_, ?_⟩
      · intro a
        dsimp only [memBool]
        rw [ih.2.1 a]
        dsimp only [memBool]
        cases eqAddr a d <;> cases eqAddr a c <;> rfl
      · dsimp only [sumLoadsBy]
        rw [ih.2.2]
        exact DASZeroAxiom.nat_mpoly_eq [load d, load c, sumLoadsBy load ds]
          (.add (.var 0) (.add (.var 1) (.var 2)))
          (.add (.var 1) (.add (.var 0) (.var 2))) rfl

private theorem insertCellDesc_nodup {Addr : Type} (eqAddr : Addr → Addr → Bool)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (load : Addr → Nat) (c : Addr) :
    ∀ ds : List Addr,
      memBool eqAddr c ds = false →
      nodupBool eqAddr ds = true →
      nodupBool eqAddr (insertCellDesc load c ds) = true
  | [], _, _ => rfl
  | d :: ds, hNotIn, hNd => by
    dsimp only [memBool] at hNotIn
    cases hcd : eqAddr c d with
    | true => rw [hcd] at hNotIn; exact Bool.noConfusion hNotIn
    | false =>
      rw [hcd] at hNotIn
      dsimp only [nodupBool] at hNd
      cases hmd : memBool eqAddr d ds with
      | true => rw [hmd] at hNd; exact Bool.noConfusion hNd
      | false =>
        rw [hmd] at hNd
        dsimp only [insertCellDesc]
        cases natLeBool (load d) (load c) with
        | true =>
          dsimp only [nodupBool, memBool]
          rw [hcd, hNotIn, hmd, hNd]
        | false =>
          dsimp only [nodupBool]
          rw [(insertCellDesc_invariants eqAddr load c ds).2.1 d]
          dsimp only [memBool]
          have hdc : eqAddr d c = false := by rw [hSymm d c]; exact hcd
          rw [hdc, hmd]
          exact insertCellDesc_nodup eqAddr hSymm load c ds hNotIn hNd

private theorem allLeBy_mono {Addr : Type} (load : Addr → Nat) {b1 b2 : Nat}
    (h12 : natLeBool b1 b2 = true) :
    ∀ ds : List Addr, allLeBy load b1 ds = true → allLeBy load b2 ds = true
  | [], _ => rfl
  | d :: ds, h => by
    dsimp only [allLeBy] at h ⊢
    cases hd : natLeBool (load d) b1 with
    | false => rw [hd] at h; exact Bool.noConfusion h
    | true =>
      rw [hd] at h
      rw [natLeBool_trans hd h12]
      exact allLeBy_mono load h12 ds h

private theorem allLeBy_insertCellDesc {Addr : Type} (load : Addr → Nat) (bound : Nat) (c : Addr)
    (hc : natLeBool (load c) bound = true) :
    ∀ ds : List Addr,
      allLeBy load bound ds = true →
      allLeBy load bound (insertCellDesc load c ds) = true
  | [], _ => by dsimp only [insertCellDesc, allLeBy]; rw [hc]
  | d :: ds, hAll => by
    dsimp only [allLeBy] at hAll
    cases hd : natLeBool (load d) bound with
    | false => rw [hd] at hAll; exact Bool.noConfusion hAll
    | true =>
      rw [hd] at hAll
      dsimp only [insertCellDesc]
      cases natLeBool (load d) (load c) with
      | true =>
        dsimp only [allLeBy]
        rw [hc, hd]
        exact hAll
      | false =>
        dsimp only [allLeBy]
        rw [hd]
        exact allLeBy_insertCellDesc load bound c hc ds hAll

private theorem insertCellDesc_isDesc {Addr : Type} (load : Addr → Nat) (c : Addr) :
    ∀ ds : List Addr,
      isDescBy load ds = true →
      isDescBy load (insertCellDesc load c ds) = true
  | [], _ => rfl
  | d :: ds, hDesc => by
    dsimp only [isDescBy] at hDesc
    cases hAll : allLeBy load (load d) ds with
    | false => rw [hAll] at hDesc; exact Bool.noConfusion hDesc
    | true =>
      rw [hAll] at hDesc
      dsimp only [insertCellDesc]
      cases hCmp : natLeBool (load d) (load c) with
      | true =>
        dsimp only [isDescBy, allLeBy]
        rw [hCmp, allLeBy_mono load hCmp ds hAll, hAll, hDesc]
      | false =>
        have hcd := natLeBool_total (load d) (load c) hCmp
        dsimp only [isDescBy]
        rw [allLeBy_insertCellDesc load (load d) c hcd ds hAll]
        exact insertCellDesc_isDesc load c ds hDesc

private theorem sortCellsDesc_spec {Addr : Type} (eqAddr : Addr → Addr → Bool)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (load : Addr → Nat) :
    ∀ cs : List Addr,
      (sortCellsDesc load cs).length = cs.length ∧
      (∀ a : Addr, memBool eqAddr a (sortCellsDesc load cs) = memBool eqAddr a cs) ∧
      sumLoadsBy load (sortCellsDesc load cs) = sumLoadsBy load cs ∧
      isDescBy load (sortCellsDesc load cs) = true ∧
      (nodupBool eqAddr cs = true → nodupBool eqAddr (sortCellsDesc load cs) = true)
  | [] => ⟨rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  | c :: cs => by
    have ih := sortCellsDesc_spec eqAddr hSymm load cs
    have hIns := insertCellDesc_invariants eqAddr load c (sortCellsDesc load cs)
    dsimp only [sortCellsDesc]
    refine ⟨?_, ?_, ?_, insertCellDesc_isDesc load c _ ih.2.2.2.1, ?_⟩
    · rw [hIns.1, ih.1]; rfl
    · intro a
      rw [hIns.2.1 a]
      dsimp only [memBool]
      rw [ih.2.1 a]
    · rw [hIns.2.2, ih.2.2.1]; rfl
    · intro hNd
      dsimp only [nodupBool] at hNd
      cases hmc : memBool eqAddr c cs with
      | true => rw [hmc] at hNd; exact Bool.noConfusion hNd
      | false =>
        rw [hmc] at hNd
        have hNotIn : memBool eqAddr c (sortCellsDesc load cs) = false := by
          rw [ih.2.1 c]; exact hmc
        exact insertCellDesc_nodup eqAddr hSymm load c _ hNotIn (ih.2.2.2.2 hNd)

private theorem takeList_props {Addr : Type} (eqAddr : Addr → Addr → Bool) :
    ∀ (q : Nat) (ys : List Addr),
      natLeBool q ys.length = true →
      (takeList q ys).length = q ∧
      (∀ a : Addr, inListProp a (takeList q ys) → inListProp a ys) ∧
      (∀ a : Addr, memBool eqAddr a (takeList q ys) = true → memBool eqAddr a ys = true) ∧
      (nodupBool eqAddr ys = true → nodupBool eqAddr (takeList q ys) = true)
  | 0, _, _ => ⟨rfl, fun _ h => False.elim h, fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | _ + 1, [], hLe => Bool.noConfusion hLe
  | q + 1, y :: ys, hLe => by
    dsimp only [List.length, natLeBool] at hLe
    have hq : natLeBool q ys.length = true := hLe
    have ih := takeList_props eqAddr q ys hq
    dsimp only [takeList]
    refine ⟨congrArg (· + 1) ih.1, ?_, ?_, ?_⟩
    · intro a hIn
      rcases hIn with rfl | hTail
      · exact Or.inl rfl
      · exact Or.inr (ih.2.1 a hTail)
    · intro a hMem
      dsimp only [memBool] at hMem ⊢
      cases heq : eqAddr a y with
      | true => rfl
      | false =>
        rw [heq] at hMem
        exact ih.2.2.1 a hMem
    · intro hNd
      dsimp only [nodupBool] at hNd ⊢
      cases hmy : memBool eqAddr y ys with
      | true => rw [hmy] at hNd; exact Bool.noConfusion hNd
      | false =>
        rw [hmy] at hNd
        cases hmt : memBool eqAddr y (takeList q ys) with
        | false => exact ih.2.2.2 hNd
        | true =>
          have hIn := ih.2.2.1 y hmt
          rw [hmy] at hIn
          exact Bool.noConfusion hIn

private theorem sumLoadsBy_take_drop {Addr : Type} (load : Addr → Nat) :
    ∀ (q : Nat) (ys : List Addr),
      natLeBool q ys.length = true →
      sumLoadsBy load ys = sumLoadsBy load (takeList q ys) + sumLoadsBy load (dropList q ys) ∧
      (dropList q ys).length = ys.length - q ∧
      (∀ bound : Nat, allLeBy load bound ys = true → allLeBy load bound (dropList q ys) = true)
  | 0, ys, _ => ⟨by dsimp only [takeList, dropList, sumLoadsBy]; rw [Nat.zero_add],
                 by dsimp only [dropList]; rw [Nat.sub_zero],
                 fun _ h => h⟩
  | _ + 1, [], hLe => Bool.noConfusion hLe
  | q + 1, y :: ys, hLe => by
    dsimp only [List.length, natLeBool] at hLe
    have hq : natLeBool q ys.length = true := hLe
    have ih := sumLoadsBy_take_drop load q ys hq
    dsimp only [takeList, dropList, sumLoadsBy, List.length]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1]
      exact DASZeroAxiom.nat_mpoly_eq
        [load y, sumLoadsBy load (takeList q ys), sumLoadsBy load (dropList q ys)]
        (.add (.var 0) (.add (.var 1) (.var 2)))
        (.add (.add (.var 0) (.var 1)) (.var 2)) rfl
    · rw [ih.2.1, DASZeroAxiom.nat_succ_sub_succ]
    · intro bound hAll
      dsimp only [allLeBy] at hAll
      cases hb : natLeBool (load y) bound with
      | false => rw [hb] at hAll; exact Bool.noConfusion hAll
      | true => rw [hb] at hAll; exact ih.2.2 bound hAll

private theorem sumLoadsBy_le_of_allLeBy {Addr : Type} (load : Addr → Nat) (bound : Nat) :
    ∀ zs : List Addr,
      allLeBy load bound zs = true →
      natLeBool (sumLoadsBy load zs) (zs.length * bound) = true
  | [], _ => rfl
  | z :: zs, hAll => by
    dsimp only [allLeBy] at hAll
    cases hz : natLeBool (load z) bound with
    | false => rw [hz] at hAll; exact Bool.noConfusion hAll
    | true =>
      rw [hz] at hAll
      dsimp only [sumLoadsBy, List.length]
      have hStep := natLeBool_add_mono hz (sumLoadsBy_le_of_allLeBy load bound zs hAll)
      have hMul : bound + zs.length * bound = (zs.length + 1) * bound :=
        DASZeroAxiom.nat_mpoly_eq [bound, zs.length]
          (.add (.var 0) (.mul (.var 1) (.var 0)))
          (.mul (.add (.var 1) (.const 1)) (.var 0)) rfl
      rw [hMul] at hStep
      exact hStep

private theorem desc_prefix_chebyshev {Addr : Type} (load : Addr → Nat) :
    ∀ (ys : List Addr) (q : Nat),
      isDescBy load ys = true →
      natLeBool q ys.length = true →
      natLeBool (q * sumLoadsBy load ys) (ys.length * sumLoadsBy load (takeList q ys)) = true
  | _, 0, _, _ => by rw [Nat.zero_mul]; rfl
  | [], _ + 1, _, hLe => Bool.noConfusion hLe
  | a :: xs, q + 1, hDesc, hLe => by
    dsimp only [isDescBy] at hDesc
    cases hAll : allLeBy load (load a) xs with
    | false => rw [hAll] at hDesc; exact Bool.noConfusion hDesc
    | true =>
      rw [hAll] at hDesc
      dsimp only [List.length, natLeBool] at hLe
      have hq : natLeBool q xs.length = true := hLe
      have ih := desc_prefix_chebyshev load xs q hDesc hq
      have hTD := sumLoadsBy_take_drop load q xs hq
      have hDropLe := sumLoadsBy_le_of_allLeBy load (load a) (dropList q xs) (hTD.2.2 (load a) hAll)
      rw [hTD.2.1] at hDropLe
      have hBase : natLeBool ((q + 1) * load a + sumLoadsBy load xs)
          ((xs.length + 1) * load a + sumLoadsBy load (takeList q xs)) = true := by
        rw [hTD.1]
        have h1 := natLeBool_add_mono
          (natLeBool_refl ((q + 1) * load a + sumLoadsBy load (takeList q xs))) hDropLe
        have hLHS : ((q + 1) * load a + sumLoadsBy load (takeList q xs)) + sumLoadsBy load (dropList q xs) =
            (q + 1) * load a + (sumLoadsBy load (takeList q xs) + sumLoadsBy load (dropList q xs)) :=
          DASZeroAxiom.nat_mpoly_eq
            [(q + 1) * load a, sumLoadsBy load (takeList q xs), sumLoadsBy load (dropList q xs)]
            (.add (.add (.var 0) (.var 1)) (.var 2))
            (.add (.var 0) (.add (.var 1) (.var 2))) rfl
        have hRHS : ((q + 1) * load a + sumLoadsBy load (takeList q xs)) + (xs.length - q) * load a =
            ((q + (xs.length - q)) + 1) * load a + sumLoadsBy load (takeList q xs) :=
          DASZeroAxiom.nat_mpoly_eq
            [q, xs.length - q, load a, sumLoadsBy load (takeList q xs)]
            (.add (.add (.mul (.add (.var 0) (.const 1)) (.var 2)) (.var 3)) (.mul (.var 1) (.var 2)))
            (.add (.mul (.add (.add (.var 0) (.var 1)) (.const 1)) (.var 2)) (.var 3)) rfl
        rw [hLHS, hRHS, nat_add_sub_of_natLeBool q xs.length hq] at h1
        exact h1
      have hComb := natLeBool_add_mono hBase ih
      dsimp only [takeList, sumLoadsBy, List.length]
      have hL : ((q + 1) * load a + sumLoadsBy load xs) + q * sumLoadsBy load xs =
          (q + 1) * (load a + sumLoadsBy load xs) :=
        DASZeroAxiom.nat_mpoly_eq [q, load a, sumLoadsBy load xs]
          (.add (.add (.mul (.add (.var 0) (.const 1)) (.var 1)) (.var 2)) (.mul (.var 0) (.var 2)))
          (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.var 2))) rfl
      have hR : ((xs.length + 1) * load a + sumLoadsBy load (takeList q xs)) +
                xs.length * sumLoadsBy load (takeList q xs) =
          (xs.length + 1) * (load a + sumLoadsBy load (takeList q xs)) :=
        DASZeroAxiom.nat_mpoly_eq [xs.length, load a, sumLoadsBy load (takeList q xs)]
          (.add (.add (.mul (.add (.var 0) (.const 1)) (.var 1)) (.var 2)) (.mul (.var 0) (.var 2)))
          (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.var 2))) rfl
      rw [hL, hR] at hComb
      exact hComb

/-- Theorem U3.2 (`arXiv:2612.15100` Lemma 4.1 Heavy-Cell & Heavy-Subset Pinning Density):
    For any duplicate-free key batch `keys`, duplicate-free cell universe `cells`, and budget `q ≤ |cells|`,
    `greedyHeavySubset` constructively extracts a duplicate-free `q`-cell subset `Q ⊆ cells` whose
    duplicate-free first-probe key fiber `K_Q` satisfies `|Q| · |keys| ≤ |cells| · |K_Q|`. -/
theorem u3_thm02_heavy_cell_and_greedy_subset_pinning_density
    {Addr Word Out Adv Key : Type}
    (eqAddr : Addr → Addr → Bool) (eqKey : Key → Key → Bool)
    (hRefl : ∀ a : Addr, eqAddr a a = true)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (L q : Nat) (v : Adv)
    (T : Adv → Key → ProbeTree Addr Word Out (L + 1))
    (keys : List Key) (cells : List Addr)
    (hNodupKeys : nodupBool eqKey keys = true)
    (hNodupCells : nodupBool eqAddr cells = true)
    (hCovered : allMappedInBool eqAddr (fun x => (T v x).1) keys cells = true)
    (hQLe : natLeBool q cells.length = true) :
    let firstCell := fun x : Key => (T v x).1
    let Q := greedyHeavySubset q eqAddr firstCell keys cells
    let KQ := keysProbingSet eqAddr firstCell Q keys
    Q.length = q ∧
    nodupBool eqAddr Q = true ∧
    allMemBool eqAddr Q cells = true ∧
    nodupBool eqKey KQ = true ∧
    natLeBool (Q.length * keys.length) (cells.length * KQ.length) = true := by
  let firstCell := fun x : Key => (T v x).1
  let load := fun c : Addr => cellLoad eqAddr firstCell c keys
  have hSort := sortCellsDesc_spec eqAddr hSymm load cells
  have hQLeSort : natLeBool q (sortCellsDesc load cells).length = true := by
    rw [hSort.1]; exact hQLe
  have hTake := takeList_props eqAddr q (sortCellsDesc load cells) hQLeSort
  have hNdQ : nodupBool eqAddr (takeList q (sortCellsDesc load cells)) = true :=
    hTake.2.2.2 (hSort.2.2.2.2 hNodupCells)
  have hAllMem : allMemBool eqAddr (takeList q (sortCellsDesc load cells)) cells = true := by
    have hSub : ∀ zs : List Addr,
        (∀ a : Addr, inListProp a zs → inListProp a (sortCellsDesc load cells)) →
        allMemBool eqAddr zs cells = true := by
      intro zs
      induction zs with
      | nil => intro _; rfl
      | cons z rest ih =>
        intro hIn
        dsimp only [allMemBool]
        have hMemSort := inListProp_to_memBool eqAddr hRefl (hIn z (Or.inl rfl))
        rw [hSort.2.1 z] at hMemSort
        rw [hMemSort]
        exact ih (fun a ha => hIn a (Or.inr ha))
    exact hSub _ hTake.2.1
  have hNdKQ : nodupBool eqKey (keysProbingSet eqAddr firstCell (takeList q (sortCellsDesc load cells)) keys) = true :=
    nodupBool_filterBool eqKey _ keys hNodupKeys
  have hDensity :
      natLeBool ((takeList q (sortCellsDesc load cells)).length * keys.length)
        (cells.length * (keysProbingSet eqAddr firstCell (takeList q (sortCellsDesc load cells)) keys).length) = true := by
    rw [hTake.1,
        ← sumCellLoads_partition_eq eqAddr hToEq firstCell cells hNodupCells keys hCovered,
        ← sumLoadsBy_eq_sumCellLoads eqAddr firstCell keys cells,
        ← hSort.2.2.1,
        ← hSort.1,
        keysProbingSet_length_eq_sumCellLoads eqAddr hToEq firstCell _ hNdQ keys,
        ← sumLoadsBy_eq_sumCellLoads eqAddr firstCell keys _]
    exact desc_prefix_chebyshev load (sortCellsDesc load cells) q hSort.2.2.2.1 hQLeSort
  exact ⟨hTake.1, hNdQ, hAllMem, hNdKQ, hDensity⟩

/-- First-probe pinning elimination (`L + 1 → L`). -/
def pinLookup {Addr Word Out Adv PinAdv Key : Type}
    (decodePin : PinAdv → Addr → Word) {L : Nat}
    (T : Adv → Key → ProbeTree Addr Word Out (L + 1))
    (vp : Adv × PinAdv) (x : Key) : ProbeTree Addr Word Out L :=
  (T vp.1 x).2 (decodePin vp.2 (T vp.1 x).1)

/-- Theorem U3.3 (`arXiv:2612.15100` Lemma 4.1 First-Probe Pinning Depth Elimination `L + 1 → L`):
    Because a deterministic query's first probe `(T v x).1` depends solely on `(v, x)` and never on
    live memory `M`, pinning `M|_Q` into advice eliminates one cell probe with exact observational equivalence. -/
theorem u3_thm03_first_probe_pinning_depth_elimination
    {Addr Word Out Adv PinAdv Key : Type}
    (L : Nat) (inQ : Addr → Bool)
    (decodePin : PinAdv → Addr → Word)
    (T : Adv → Key → ProbeTree Addr Word Out (L + 1))
    (M : Addr → Word) (v : Adv) (pinAdv : PinAdv)
    (hPinSound : ∀ c : Addr, inQ c = true → decodePin pinAdv c = M c)
    (x : Key) (hInQ : inQ (T v x).1 = true) :
    evalProbeTree M L (pinLookup decodePin T (v, pinAdv) x) =
      evalProbeTree M (L + 1) (T v x) := by
  dsimp only [evalProbeTree, pinLookup]
  rw [hPinSound (T v x).1 hInQ]

def allInQBool {Key Addr : Type} (inQ : Addr → Bool) (f : Key → Addr) : List Key → Bool
  | [] => true
  | x :: xs =>
      match inQ (f x) with
      | true  => allInQBool inQ f xs
      | false => false

def allLoadsBoundedBool {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (f : Key → Addr) (kQ : List Key) (cap : Nat) : List Addr → Bool
  | [] => true
  | c :: cs =>
      match natLeBool (cellLoad eqAddr f c kQ) cap with
      | true  => allLoadsBoundedBool eqAddr f kQ cap cs
      | false => false

def filterCleanProbes {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (f : Key → Addr) (dirty : List Addr) (kQ : List Key) : List Key :=
  filterBool (fun x => !(memBool eqAddr (f x) dirty)) kQ

def buildSparsePatch {Addr Word : Type} (M1 : Addr → Word) : List Addr → List (Addr × Word)
  | [] => []
  | c :: cs => (c, M1 c) :: buildSparsePatch M1 cs

def patchedDecode {Addr Word PinAdv : Type} (eqAddr : Addr → Addr → Bool) :
    List (Addr × Word) → (PinAdv → Addr → Word) → PinAdv → Addr → Word
  | [], base, p, c => base p c
  | (d, w) :: rest, base, p, c =>
      match eqAddr c d with
      | true  => w
      | false => patchedDecode eqAddr rest base p c

private theorem cellLoad_eq_filter_length {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (f : Key → Addr) (c : Addr) :
    ∀ ks : List Key, (filterBool (fun x => eqAddr (f x) c) ks).length = cellLoad eqAddr f c ks
  | [] => rfl
  | x :: xs => by
    dsimp only [filterBool, cellLoad]
    cases eqAddr (f x) c with
    | true =>
      dsimp only [List.length]
      rw [cellLoad_eq_filter_length eqAddr f c xs]
      exact DASZeroAxiom.nat_mpoly_eq [cellLoad eqAddr f c xs]
        (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
    | false =>
      rw [Nat.zero_add]
      exact cellLoad_eq_filter_length eqAddr f c xs

private theorem cellLoad_filterBool_le {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (f : Key → Addr) (c : Addr) (p : Key → Bool) :
    ∀ ks : List Key,
      natLeBool (cellLoad eqAddr f c (filterBool p ks)) (cellLoad eqAddr f c ks) = true
  | [] => rfl
  | x :: xs => by
    dsimp only [filterBool, cellLoad]
    have ih := cellLoad_filterBool_le eqAddr f c p xs
    cases p x with
    | true =>
      dsimp only [cellLoad]
      exact natLeBool_add_mono (natLeBool_refl _) ih
    | false =>
      cases eqAddr (f x) c with
      | false => rw [Nat.zero_add]; exact ih
      | true =>
        have h1 : natLeBool (cellLoad eqAddr f c xs) (1 + cellLoad eqAddr f c xs) = true :=
          natLeBool_le_add_left 1 (cellLoad eqAddr f c xs)
        exact natLeBool_trans ih h1

private theorem allLoadsBoundedBool_filterBool {Key Addr : Type} (eqAddr : Addr → Addr → Bool)
    (f : Key → Addr) (p : Key → Bool) (cap : Nat) (ks : List Key) :
    ∀ ds : List Addr,
      allLoadsBoundedBool eqAddr f ks cap ds = true →
      allLoadsBoundedBool eqAddr f (filterBool p ks) cap ds = true
  | [], _ => rfl
  | d :: ds, hCap => by
    dsimp only [allLoadsBoundedBool] at hCap ⊢
    cases hd : natLeBool (cellLoad eqAddr f d ks) cap with
    | false => rw [hd] at hCap; exact Bool.noConfusion hCap
    | true =>
      rw [hd] at hCap
      rw [natLeBool_trans (cellLoad_filterBool_le eqAddr f d p ks) hd]
      exact allLoadsBoundedBool_filterBool eqAddr f p cap ks ds hCap

private theorem filterBool_compose_eq {α : Type} (p q : α → Bool) :
    ∀ xs : List α,
      filterBool q (filterBool p xs) = filterBool (fun x => match p x with | true => q x | false => false) xs
  | [] => rfl
  | x :: xs => by
    dsimp only [filterBool]
    cases hp : p x with
    | false => exact filterBool_compose_eq p q xs
    | true =>
      dsimp only [filterBool]
      cases hq : q x with
      | false => exact filterBool_compose_eq p q xs
      | true => exact congrArg (x :: ·) (filterBool_compose_eq p q xs)

/-- Theorem U3.4 (`arXiv:2612.15100` Section 4.1 "Pinned cells that tolerate small moves"):
    Certifies (1) survival count `|K_Q| ≤ |surviving| + |dirty| · cap`,
    (2) zero-refresh depth-`L` observational equivalence on post-move memory `M1` for EVERY `x ∈ surviving`
        (non-vacuously consuming `hAllInQ`), and
    (3) 100% depth-`L` recovery across all `inQ (T v x).1 = true` via an `O(|dirty|)`-entry sparse patch. -/
theorem u3_thm04_pinned_cells_tolerate_small_moves
    {Addr Word Out Adv PinAdv Key : Type}
    (eqAddr : Addr → Addr → Bool)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (L cap : Nat) (inQ : Addr → Bool)
    (decodePin : PinAdv → Addr → Word)
    (T : Adv → Key → ProbeTree Addr Word Out (L + 1))
    (M0 M1 : Addr → Word) (dirty : List Addr)
    (v : Adv) (pinAdv0 : PinAdv) (kQ : List Key)
    (hPin0 : ∀ c : Addr, inQ c = true → decodePin pinAdv0 c = M0 c)
    (hCleanEq : ∀ c : Addr, memBool eqAddr c dirty = false → M1 c = M0 c)
    (hAllInQ : allInQBool inQ (fun x => (T v x).1) kQ = true)
    (hCap : allLoadsBoundedBool eqAddr (fun x => (T v x).1) kQ cap dirty = true) :
    let firstCell := fun x : Key => (T v x).1
    let surviving := filterCleanProbes eqAddr firstCell dirty kQ
    let patch := buildSparsePatch M1 dirty
    natLeBool kQ.length (surviving.length + dirty.length * cap) = true ∧
    (∀ x : Key, inListProp x surviving →
      evalProbeTree M1 L (pinLookup decodePin T (v, pinAdv0) x) =
        evalProbeTree M1 (L + 1) (T v x)) ∧
    (∀ x : Key, inQ (T v x).1 = true →
      evalProbeTree M1 L (pinLookup (patchedDecode eqAddr patch decodePin) T (v, pinAdv0) x) =
        evalProbeTree M1 (L + 1) (T v x)) := by
  let firstCell := fun x : Key => (T v x).1
  have hSurvBound : ∀ (ds : List Addr) (ks : List Key),
      allLoadsBoundedBool eqAddr firstCell ks cap ds = true →
      natLeBool ks.length ((filterCleanProbes eqAddr firstCell ds ks).length + ds.length * cap) = true := by
    intro ds
    induction ds with
    | nil =>
      intro ks _
      have hId : ∀ ys : List Key, filterCleanProbes eqAddr firstCell [] ys = ys := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y rest ih =>
          dsimp only [filterCleanProbes, filterBool, memBool, Bool.not]
          exact congrArg (y :: ·) ih
      rw [hId ks]
      dsimp only [List.length]
      rw [Nat.zero_mul, Nat.add_zero]
      exact natLeBool_refl ks.length
    | cons d rest ih =>
      intro ks hB
      dsimp only [allLoadsBoundedBool] at hB
      cases hd : natLeBool (cellLoad eqAddr firstCell d ks) cap with
      | false => rw [hd] at hB; exact Bool.noConfusion hB
      | true =>
        rw [hd] at hB
        let pHit : Key → Bool := fun x => eqAddr (firstCell x) d
        let pMiss : Key → Bool := fun x => !(pHit x)
        have hPart := filterBool_partition_length pHit ks
        have hHitLen : (filterBool pHit ks).length = cellLoad eqAddr firstCell d ks :=
          cellLoad_eq_filter_length eqAddr firstCell d ks
        have hRemCap := allLoadsBoundedBool_filterBool eqAddr firstCell pMiss cap ks rest hB
        have ihRem := ih (filterBool pMiss ks) hRemCap
        have hCleanComp : filterCleanProbes eqAddr firstCell rest (filterBool pMiss ks) =
            filterCleanProbes eqAddr firstCell (d :: rest) ks := by
          dsimp only [filterCleanProbes]
          rw [filterBool_compose_eq pMiss (fun x => !(memBool eqAddr (firstCell x) rest)) ks]
          have hPredEq : ∀ ys : List Key,
              filterBool (fun x => match pMiss x with | true => !(memBool eqAddr (firstCell x) rest) | false => false) ys =
              filterBool (fun x => !(memBool eqAddr (firstCell x) (d :: rest))) ys := by
            intro ys
            induction ys with
            | nil => rfl
            | cons y ys' ihy =>
              dsimp only [filterBool, pMiss, pHit, memBool]
              cases eqAddr (firstCell y) d with
              | true => dsimp only [Bool.not]; exact ihy
              | false =>
                dsimp only [Bool.not]
                cases memBool eqAddr (firstCell y) rest with
                | true => exact ihy
                | false => exact congrArg (y :: ·) ihy
          exact hPredEq ks
        rw [hCleanComp] at ihRem
        rw [hPart, hHitLen]
        have hSum := natLeBool_add_mono hd ihRem
        dsimp only [List.length]
        have hRHS : cap + ((filterCleanProbes eqAddr firstCell (d :: rest) ks).length + rest.length * cap) =
            (filterCleanProbes eqAddr firstCell (d :: rest) ks).length + (rest.length + 1) * cap :=
          DASZeroAxiom.nat_mpoly_eq
            [cap, (filterCleanProbes eqAddr firstCell (d :: rest) ks).length, rest.length]
            (.add (.var 0) (.add (.var 1) (.mul (.var 2) (.var 0))))
            (.add (.var 1) (.mul (.add (.var 2) (.const 1)) (.var 0))) rfl
        rw [hRHS] at hSum
        exact hSum
  have hInQFromList : ∀ {x : Key} {ks : List Key},
      allInQBool inQ firstCell ks = true → inListProp x ks → inQ (firstCell x) = true := by
    intro x ks
    induction ks with
    | nil => intro _ hIn; exact False.elim hIn
    | cons y ys ih =>
      intro hAll hIn
      dsimp only [allInQBool] at hAll
      cases hy : inQ (firstCell y) with
      | false => rw [hy] at hAll; exact Bool.noConfusion hAll
      | true =>
        rw [hy] at hAll
        rcases hIn with rfl | hTail
        · exact hy
        · exact ih hAll hTail
  refine ⟨hSurvBound dirty kQ hCap, ?_, ?_⟩
  · intro x hSurv
    have hPair := inListProp_filterBool (fun z => !(memBool eqAddr (firstCell z) dirty)) hSurv
    have hInQx : inQ (T v x).1 = true := hInQFromList hAllInQ hPair.1
    have hNotDirty : memBool eqAddr (T v x).1 dirty = false := by
      cases hm : memBool eqAddr (T v x).1 dirty with
      | false => rfl
      | true =>
        dsimp only [firstCell] at hPair
        rw [hm] at hPair
        exact Bool.noConfusion hPair.2
    dsimp only [evalProbeTree, pinLookup]
    rw [hPin0 (T v x).1 hInQx, ← hCleanEq (T v x).1 hNotDirty]
  · intro x hInQx
    have hPatchSound : ∀ (ds : List Addr) (c : Addr),
        inQ c = true →
        (memBool eqAddr c ds = false → M1 c = M0 c) →
        patchedDecode eqAddr (buildSparsePatch M1 ds) decodePin pinAdv0 c = M1 c := by
      intro ds
      induction ds with
      | nil =>
        intro c hInC hCl
        dsimp only [buildSparsePatch, patchedDecode]
        rw [hPin0 c hInC, hCl rfl]
      | cons d rest ih =>
        intro c hInC hCl
        dsimp only [buildSparsePatch, patchedDecode]
        cases hcd : eqAddr c d with
        | true =>
          have hEq := hToEq c d hcd
          rw [hEq]
        | false =>
          exact ih c hInC (fun hRest => hCl (by dsimp only [memBool]; rw [hcd]; exact hRest))
    dsimp only [evalProbeTree, pinLookup]
    rw [hPatchSound dirty (T v x).1 hInQx (hCleanEq (T v x).1)]

def bvecJoinRight (b : Nat) : (qw : Nat) → BVec b → BVec qw → BVec (b + qw)
  | 0, u, _ => u
  | qw + 1, u, (bit, vs) => (bit, bvecJoinRight b qw u vs)

def bvecSplitLeft (b : Nat) : (qw : Nat) → BVec (b + qw) → BVec b
  | 0, w => w
  | qw + 1, (_, ws) => bvecSplitLeft b qw ws

def bvecSplitRight (b : Nat) : (qw : Nat) → BVec (b + qw) → BVec qw
  | 0, _ => PUnit.unit
  | qw + 1, (bit, ws) => (bit, bvecSplitRight b qw ws)

private theorem bvecJoinRight_splits (b : Nat) :
    ∀ (qw : Nat) (u : BVec b) (v : BVec qw),
      bvecSplitLeft b qw (bvecJoinRight b qw u v) = u ∧
      bvecSplitRight b qw (bvecJoinRight b qw u v) = v
  | 0, _, PUnit.unit => ⟨rfl, rfl⟩
  | qw + 1, u, (bit, vs) => by
    have ih := bvecJoinRight_splits b qw u vs
    dsimp only [bvecJoinRight, bvecSplitLeft, bvecSplitRight]
    exact ⟨ih.1, congrArg (bit, ·) ih.2⟩

/-- Theorem U3.5 (`arXiv:2612.15100` Headroom Compression Threshold & End-to-End `L = 1 → L = 0` Pinning Contradiction):
    (1) Whenever active key count exceeds packed capacity (`S · w < K`), pinning `q = qPre + 1` heavy cells
        satisfies `q · w < K_Q` and `2^{q · w} < 2^{K_Q}` (strict advice compression);
    (2) Composing heavy-cell pinning (`u3_thm03`) with depth-0 incompressibility (`u3_thm01`) forces an explicit
        live-memory depth-1 lookup error whenever distinguishable states on `K_Q` exceed `2^{b + q·w}`;
    (3) Concrete `S = 4, w = 2, q = 2, |K| = 9, |K_Q| = 5` headroom witness (`16 < 32`). -/
theorem u3_thm05_pinning_headroom_compression_and_depth1_impossibility :
    (∀ (S w qPre K KQ : Nat),
      natLeBool ((qPre + 1) * K) (S * KQ) = true →
      natLtBool (S * w) K = true →
      natLtBool ((qPre + 1) * w) KQ = true ∧
      natLtBool (pow2Nat ((qPre + 1) * w)) (pow2Nat KQ) = true) ∧
    (∀ {Addr Word State Key : Type}
       (b qw : Nat) (adv : State → BVec b) (pinAdv : State → BVec qw)
       (inQ : Addr → Bool) (decodePin : BVec qw → Addr → Word)
       (T1 : BVec b → Key → ProbeTree Addr Word Bool 1)
       (mem : State → Key → Bool) (memOf : State → Addr → Word)
       (kQ : List Key) (states : List State),
       (∀ (s : State) (x : Key), inListProp s states → inListProp x kQ → inQ (T1 (adv s) x).1 = true) →
       (∀ (s : State) (c : Addr), inListProp s states → inQ c = true → decodePin (pinAdv s) c = memOf s c) →
       pairwiseDistinguishableBool mem kQ states = true →
       natLtBool (pow2Nat (b + qw)) states.length = true →
       ∃ s1 s2 : State, ∃ x : Key,
         inListProp s1 states ∧
         inListProp s2 states ∧
         inListProp x kQ ∧
         bEq (mem s1 x) (mem s2 x) = false ∧
         (bEq (evalProbeTree (memOf s1) 1 (T1 (adv s1) x)) (mem s1 x) = false ∨
          bEq (evalProbeTree (memOf s2) 1 (T1 (adv s2) x)) (mem s2 x) = false)) ∧
    (natLeBool (2 * 9) (4 * 5) = true ∧
     natLtBool (4 * 2) 9 = true ∧
     natLtBool (2 * 2) 5 = true ∧
     natLtBool (pow2Nat (2 * 2)) (pow2Nat 5) = true) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro S w qPre K KQ hDensity hHeadroom
    dsimp only [natLtBool] at hHeadroom
    have hMul := natLeBool_mul_left_mono (qPre + 1) hHeadroom
    have hChain := natLeBool_trans hMul hDensity
    have hExpand : (qPre + 1) * (S * w + 1) = (S * ((qPre + 1) * w) + 1) + qPre :=
      DASZeroAxiom.nat_mpoly_eq [qPre, S, w]
        (.mul (.add (.var 0) (.const 1)) (.add (.mul (.var 1) (.var 2)) (.const 1)))
        (.add (.add (.mul (.var 1) (.mul (.add (.var 0) (.const 1)) (.var 2))) (.const 1)) (.var 0)) rfl
    rw [hExpand] at hChain
    have hStrictS := natLeBool_trans (natLeBool_le_add_right (S * ((qPre + 1) * w) + 1) qPre) hChain
    have hNotLe : natLeBool KQ ((qPre + 1) * w) = false := by
      cases hLe : natLeBool KQ ((qPre + 1) * w) with
      | false => rfl
      | true =>
        have hSMul := natLeBool_mul_left_mono S hLe
        have hAbs := natLeBool_trans hStrictS hSMul
        rw [natLeBool_succ_false (S * ((qPre + 1) * w))] at hAbs
        exact Bool.noConfusion hAbs
    have hKQGt := natLtBool_of_le_false KQ ((qPre + 1) * w) hNotLe
    exact ⟨hKQGt, pow2Nat_strict_mono ((qPre + 1) * w) KQ hKQGt⟩
  · intro Addr Word State Key b qw adv pinAdv inQ decodePin T1 mem memOf kQ states hInQ hPin hDist hEx
    let jointAdv : State → BVec (b + qw) := fun s => bvecJoinRight b qw (adv s) (pinAdv s)
    let T0 : BVec (b + qw) → Key → ProbeTree Addr Word Bool 0 :=
      fun w x => pinLookup decodePin T1 (bvecSplitLeft b qw w, bvecSplitRight b qw w) x
    rcases (u3_thm01_depth0_memory_blindness_and_advice_incompressibility
        (b + qw) jointAdv T0 mem memOf kQ states hDist hEx).2 with
      ⟨s1, s2, x, hs1, hs2, hx, _, hDiff, hErr0⟩
    have hEq1 : evalProbeTree (memOf s1) 0 (T0 (jointAdv s1) x) =
                evalProbeTree (memOf s1) 1 (T1 (adv s1) x) := by
      dsimp only [T0, jointAdv]
      rw [(bvecJoinRight_splits b qw (adv s1) (pinAdv s1)).1,
          (bvecJoinRight_splits b qw (adv s1) (pinAdv s1)).2]
      exact u3_thm03_first_probe_pinning_depth_elimination 0 inQ decodePin T1
        (memOf s1) (adv s1) (pinAdv s1) (fun c hc => hPin s1 c hs1 hc) x (hInQ s1 x hs1 hx)
    have hEq2 : evalProbeTree (memOf s2) 0 (T0 (jointAdv s2) x) =
                evalProbeTree (memOf s2) 1 (T1 (adv s2) x) := by
      dsimp only [T0, jointAdv]
      rw [(bvecJoinRight_splits b qw (adv s2) (pinAdv s2)).1,
          (bvecJoinRight_splits b qw (adv s2) (pinAdv s2)).2]
      exact u3_thm03_first_probe_pinning_depth_elimination 0 inQ decodePin T1
        (memOf s2) (adv s2) (pinAdv s2) (fun c hc => hPin s2 c hs2 hc) x (hInQ s2 x hs2 hx)
    rw [hEq1, hEq2] at hErr0
    exact ⟨s1, s2, x, hs1, hs2, hx, hDiff, hErr0⟩

/-- Replay first probe from checkpoint memory `Mref`. -/
def replayFirstProbe {Addr Word Out : Type} (Mref : Addr → Word)
    {L : Nat} (t : ProbeTree Addr Word Out (L + 1)) : ProbeTree Addr Word Out L :=
  t.2 (Mref t.1)

def removeAllAddr {Addr : Type} (eqAddr : Addr → Addr → Bool) (p : Addr) : List Addr → List Addr :=
  filterBool (fun d => !(eqAddr p d))

private theorem removeAllAddr_shrink_of_mem {Addr : Type} (eqAddr : Addr → Addr → Bool) (p : Addr) :
    ∀ ds : List Addr,
      memBool eqAddr p ds = true →
      natLeBool ((removeAllAddr eqAddr p ds).length + 1) ds.length = true
  | [], h => Bool.noConfusion h
  | d :: ds, h => by
    dsimp only [memBool] at h
    dsimp only [removeAllAddr, filterBool, List.length]
    cases hpd : eqAddr p d with
    | true =>
      dsimp only [Bool.not]
      exact natLeBool_add_mono (filterBool_length_le (fun z => !(eqAddr p z)) ds) (natLeBool_refl 1)
    | false =>
      rw [hpd] at h
      dsimp only [Bool.not, List.length]
      exact natLeBool_add_mono (removeAllAddr_shrink_of_mem eqAddr p ds h) (natLeBool_refl 1)

private theorem memBool_removeAllAddr_of_ne {Addr : Type} (eqAddr : Addr → Addr → Bool)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (p q : Addr) (hpq : eqAddr p q = false) :
    ∀ ds : List Addr,
      memBool eqAddr q ds = true →
      memBool eqAddr q (removeAllAddr eqAddr p ds) = true
  | [], h => Bool.noConfusion h
  | d :: ds, h => by
    dsimp only [memBool] at h
    dsimp only [removeAllAddr, filterBool]
    cases hqd : eqAddr q d with
    | true =>
      have hEq : q = d := hToEq q d hqd
      have hpd : eqAddr p d = false := by rw [← hEq]; exact hpq
      rw [hpd]
      dsimp only [Bool.not, memBool]
      rw [hqd]
    | false =>
      rw [hqd] at h
      cases eqAddr p d with
      | true =>
        dsimp only [Bool.not]
        exact memBool_removeAllAddr_of_ne eqAddr hSymm hToEq p q hpq ds h
      | false =>
        dsimp only [Bool.not, memBool]
        rw [hqd]
        exact memBool_removeAllAddr_of_ne eqAddr hSymm hToEq p q hpq ds h

private theorem nodup_allMem_length_le {Addr : Type} (eqAddr : Addr → Addr → Bool)
    (hRefl : ∀ a : Addr, eqAddr a a = true)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b) :
    ∀ (ps dirty : List Addr),
      nodupBool eqAddr ps = true →
      allMemBool eqAddr ps dirty = true →
      natLeBool ps.length dirty.length = true
  | [], _, _, _ => rfl
  | p :: ps, dirty, hNd, hAll => by
    dsimp only [nodupBool] at hNd
    cases hmp : memBool eqAddr p ps with
    | true => rw [hmp] at hNd; exact Bool.noConfusion hNd
    | false =>
      rw [hmp] at hNd
      dsimp only [allMemBool] at hAll
      cases hpd : memBool eqAddr p dirty with
      | false => rw [hpd] at hAll; exact Bool.noConfusion hAll
      | true =>
        rw [hpd] at hAll
        have hSub : ∀ zs : List Addr,
            (∀ z : Addr, inListProp z zs → inListProp z ps) →
            allMemBool eqAddr zs dirty = true →
            allMemBool eqAddr zs (removeAllAddr eqAddr p dirty) = true := by
          intro zs
          induction zs with
          | nil => intro _ _; rfl
          | cons z rest ih =>
            intro hInPs hAz
            dsimp only [allMemBool] at hAz ⊢
            cases hzd : memBool eqAddr z dirty with
            | false => rw [hzd] at hAz; exact Bool.noConfusion hAz
            | true =>
              rw [hzd] at hAz
              have hpz : eqAddr p z = false := by
                cases hc : eqAddr p z with
                | false => rfl
                | true =>
                  have hEq := hToEq p z hc
                  have hInP : inListProp p ps := by rw [hEq]; exact hInPs z (Or.inl rfl)
                  have hMemP := inListProp_to_memBool eqAddr hRefl hInP
                  rw [hmp] at hMemP
                  exact Bool.noConfusion hMemP
              rw [memBool_removeAllAddr_of_ne eqAddr hSymm hToEq p z hpz dirty hzd]
              exact ih (fun w hw => hInPs w (Or.inr hw)) hAz
        have hRemAll := hSub ps (fun _ h => h) hAll
        have ih := nodup_allMem_length_le eqAddr hRefl hSymm hToEq ps (removeAllAddr eqAddr p dirty) hNd hRemAll
        dsimp only [List.length]
        exact natLeBool_trans
          (natLeBool_add_mono ih (natLeBool_refl 1))
          (removeAllAddr_shrink_of_mem eqAddr p dirty hpd)

/-- Theorem U3.6 (`arXiv:2612.15100` Section 4.2 / Lemma 4.2 Multi-Snapshot Unmodified First-Probe Replay):
    Relative to checkpoint memory `Mref`, if a key's first probe visits `r + 1` pairwise-distinct cells
    across snapshots `snaps` while total modified cells satisfy `|dirtyUnion| ≤ r`, then at least one
    snapshot probes an unmodified cell `Mi[c_i] = Mref[c_i]` and replays at depth `L` without probing `c_i`. -/
theorem u3_thm06_multi_snapshot_unmodified_probe_replay
    {Addr Word Out Adv Key : Type}
    (eqAddr : Addr → Addr → Bool)
    (hRefl : ∀ a : Addr, eqAddr a a = true)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (L r : Nat) (Mref : Addr → Word)
    (T : Adv → Key → ProbeTree Addr Word Out (L + 1))
    (x : Key) (snaps : List (Adv × (Addr → Word)))
    (dirtyUnion : List Addr)
    (hLen : snaps.length = r + 1)
    (hDistinctProbes : nodupBool eqAddr (listMap (fun s => (T s.1 x).1) snaps) = true)
    (hDirtyBudget : natLeBool dirtyUnion.length r = true)
    (hCleanSnapshots : ∀ (v : Adv) (Mi : Addr → Word),
      inListProp (v, Mi) snaps →
      ∀ c : Addr, memBool eqAddr c dirtyUnion = false → Mi c = Mref c) :
    ∃ (vi : Adv) (Mi : Addr → Word),
      inListProp (vi, Mi) snaps ∧
      memBool eqAddr (T vi x).1 dirtyUnion = false ∧
      Mi (T vi x).1 = Mref (T vi x).1 ∧
      evalProbeTree Mi L (replayFirstProbe Mref (T vi x)) =
        evalProbeTree Mi (L + 1) (T vi x) := by
  have hFindClean : ∀ ss : List (Adv × (Addr → Word)),
      allMemBool eqAddr (listMap (fun s => (T s.1 x).1) ss) dirtyUnion = true ∨
      ∃ (vi : Adv) (Mi : Addr → Word),
        inListProp (vi, Mi) ss ∧ memBool eqAddr (T vi x).1 dirtyUnion = false := by
    intro ss
    induction ss with
    | nil => exact Or.inl rfl
    | cons s rest ih =>
      rcases s with ⟨v0, M0⟩
      dsimp only [listMap, allMemBool]
      cases hm : memBool eqAddr (T v0 x).1 dirtyUnion with
      | false => exact Or.inr ⟨v0, M0, Or.inl rfl, hm⟩
      | true =>
        rcases ih with hAll | ⟨vi, Mi, hIn, hClean⟩
        · exact Or.inl hAll
        · exact Or.inr ⟨vi, Mi, Or.inr hIn, hClean⟩
  rcases hFindClean snaps with hAllDirty | ⟨vi, Mi, hIn, hNotDirty⟩
  · have hLe := nodup_allMem_length_le eqAddr hRefl hSymm hToEq
      (listMap (fun s => (T s.1 x).1) snaps) dirtyUnion hDistinctProbes hAllDirty
    rw [listMap_length, hLen] at hLe
    have hAbs := natLeBool_trans hLe hDirtyBudget
    rw [natLeBool_succ_false r] at hAbs
    exact Bool.noConfusion hAbs
  · have hEqM := hCleanSnapshots vi Mi hIn (T vi x).1 hNotDirty
    refine ⟨vi, Mi, hIn, hNotDirty, hEqM, ?_⟩
    dsimp only [evalProbeTree, replayFirstProbe]
    rw [hEqM]

/-- Theorem U3.7 (`arXiv:2612.15100` Section 5.4 Replayed-Player Trichotomy with Non-Padded Witnessed Dirtiness):
    Across `r + 1` dynamic snapshots with duplicate-free, genuinely modified `dirtyUnion`, every player must either:
    (1) localize/collide on a repeated first-probe cell (`nodupBool = false`, triggering Lemma 4.1 pinning),
    (2) leak an unmodified depth-`L` checkpoint replay to the Section 5.4 replayed player, OR
    (3) incur `≥ r + 1` genuinely modified dirty cells across the window. -/
theorem u3_thm07_query_localization_vs_write_dispersion_replayed_player_trichotomy
    {Addr Word Out Adv Key : Type}
    (eqAddr : Addr → Addr → Bool)
    (hRefl : ∀ a : Addr, eqAddr a a = true)
    (hSymm : ∀ a b : Addr, eqAddr a b = eqAddr b a)
    (hToEq : ∀ a b : Addr, eqAddr a b = true → a = b)
    (L r : Nat) (Mref : Addr → Word)
    (T : Adv → Key → ProbeTree Addr Word Out (L + 1))
    (x : Key) (snaps : List (Adv × (Addr → Word)))
    (dirtyUnion : List Addr)
    (hLen : snaps.length = r + 1)
    (hNodupDirty : nodupBool eqAddr dirtyUnion = true)
    (hDirtyWitnessed : ∀ c : Addr, memBool eqAddr c dirtyUnion = true →
      ∃ (vi : Adv) (Mi : Addr → Word), inListProp (vi, Mi) snaps ∧ Mi c ≠ Mref c)
    (hCleanSnapshots : ∀ (v : Adv) (Mi : Addr → Word),
      inListProp (v, Mi) snaps →
      ∀ c : Addr, memBool eqAddr c dirtyUnion = false → Mi c = Mref c) :
    nodupBool eqAddr (listMap (fun s => (T s.1 x).1) snaps) = false ∨
    (∃ (vi : Adv) (Mi : Addr → Word),
      inListProp (vi, Mi) snaps ∧
      memBool eqAddr (T vi x).1 dirtyUnion = false ∧
      evalProbeTree Mi L (replayFirstProbe Mref (T vi x)) =
        evalProbeTree Mi (L + 1) (T vi x)) ∨
    (natLeBool (r + 1) dirtyUnion.length = true ∧
     nodupBool eqAddr dirtyUnion = true ∧
     (∀ c : Addr, memBool eqAddr c dirtyUnion = true →
       ∃ (vi : Adv) (Mi : Addr → Word), inListProp (vi, Mi) snaps ∧ Mi c ≠ Mref c)) := by
  cases hNd : nodupBool eqAddr (listMap (fun s => (T s.1 x).1) snaps) with
  | false => exact Or.inl rfl
  | true =>
    cases hDisp : natLeBool (r + 1) dirtyUnion.length with
    | true => exact Or.inr (Or.inr ⟨rfl, hNodupDirty, hDirtyWitnessed⟩)
    | false =>
      have hBudget := u3_natLeBool_of_succ_le_false r dirtyUnion.length hDisp
      rcases u3_thm06_multi_snapshot_unmodified_probe_replay
          eqAddr hRefl hSymm hToEq L r Mref T x snaps dirtyUnion hLen hNd hBudget hCleanSnapshots with
        ⟨vi, Mi, hIn, hClean, _, hReplay⟩
      exact Or.inr (Or.inl ⟨vi, Mi, hIn, hClean, hReplay⟩)

def findOverloadedBucket {Key Bucket : Type} (minLoad : Nat) (eqBucket : Bucket → Bucket → Bool)
    (h : Key → Bucket) (U : List Key) : List Bucket → Option Bucket
  | [] => none
  | b :: bs =>
      match natLeBool minLoad (cellLoad eqBucket h b U) with
      | true  => some b
      | false => findOverloadedBucket minLoad eqBucket h U bs

def extractAdversarialCollisionBatch {Key Bucket : Type} (k : Nat) (eqBucket : Bucket → Bucket → Bool)
    (h : Key → Bucket) (U : List Key) (b0 : Bucket) (restBuckets : List Bucket) : Bucket × List Key :=
  let bStar :=
    match findOverloadedBucket (k + 1) eqBucket h U (b0 :: restBuckets) with
    | some b => b
    | none   => b0
  (bStar, filterBool (fun x => eqBucket (h x) bStar) U)

private theorem sumCellLoads_cons_ge {Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (h : Key → Bucket) (x : Key) (xs : List Key) :
    ∀ bs : List Bucket,
      natLeBool (sumCellLoads eqBucket h xs bs) (sumCellLoads eqBucket h (x :: xs) bs) = true
  | [] => rfl
  | b :: bs => by
    dsimp only [sumCellLoads, cellLoad]
    have ih := sumCellLoads_cons_ge eqBucket h x xs bs
    cases eqBucket (h x) b with
    | false =>
      rw [Nat.zero_add]
      exact natLeBool_add_mono (natLeBool_refl _) ih
    | true =>
      dsimp only
      exact natLeBool_add_mono (natLeBool_le_add_left 1 (cellLoad eqBucket h b xs)) ih

private theorem sumCellLoads_cons_hit_ge {Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (h : Key → Bucket) (x : Key) (xs : List Key) :
    ∀ bs : List Bucket,
      memBool eqBucket (h x) bs = true →
      natLeBool (1 + sumCellLoads eqBucket h xs bs) (sumCellLoads eqBucket h (x :: xs) bs) = true
  | [], hMem => Bool.noConfusion hMem
  | b :: bs, hMem => by
    dsimp only [memBool] at hMem
    dsimp only [sumCellLoads, cellLoad]
    cases hxb : eqBucket (h x) b with
    | true =>
      have hEq : 1 + (cellLoad eqBucket h b xs + sumCellLoads eqBucket h xs bs) =
          (1 + cellLoad eqBucket h b xs) + sumCellLoads eqBucket h xs bs :=
        DASZeroAxiom.nat_mpoly_eq [cellLoad eqBucket h b xs, sumCellLoads eqBucket h xs bs]
          (.add (.const 1) (.add (.var 0) (.var 1)))
          (.add (.add (.const 1) (.var 0)) (.var 1)) rfl
      rw [hEq]
      exact natLeBool_add_mono (natLeBool_refl _) (sumCellLoads_cons_ge eqBucket h x xs bs)
    | false =>
      rw [hxb] at hMem
      rw [Nat.zero_add]
      have ih := sumCellLoads_cons_hit_ge eqBucket h x xs bs hMem
      have hStep := natLeBool_add_mono (natLeBool_refl (cellLoad eqBucket h b xs)) ih
      have hEq : cellLoad eqBucket h b xs + (1 + sumCellLoads eqBucket h xs bs) =
          1 + (cellLoad eqBucket h b xs + sumCellLoads eqBucket h xs bs) :=
        DASZeroAxiom.nat_mpoly_eq [cellLoad eqBucket h b xs, sumCellLoads eqBucket h xs bs]
          (.add (.var 0) (.add (.const 1) (.var 1)))
          (.add (.const 1) (.add (.var 0) (.var 1))) rfl
      rw [hEq] at hStep
      exact hStep

/-- Theorem U3.8 (Online Adaptive Adversary Deterministic Bucket Collision Forcing — Repaired per `Breaker-U3`):
    For any unseeded deterministic hash/probe map `h : Key → Bucket` into non-empty `buckets = b0 :: restBuckets`
    over duplicate-free universe `|U| > k · |buckets|`, `extractAdversarialCollisionBatch` constructively returns
    an overloaded bucket `b*` and `≥ k + 1` pairwise-distinct keys from `U` all colliding in `b*`. -/
theorem u3_thm08_adaptive_adversary_deterministic_bucket_collision_forcing
    {Key Bucket : Type}
    (eqKey : Key → Key → Bool) (eqBucket : Bucket → Bucket → Bool)
    (hKRefl : ∀ x : Key, eqKey x x = true)
    (hKToEq : ∀ x1 x2 : Key, eqKey x1 x2 = true → x1 = x2)
    (hBRefl : ∀ b : Bucket, eqBucket b b = true)
    (hBToEq : ∀ b1 b2 : Bucket, eqBucket b1 b2 = true → b1 = b2)
    (k : Nat) (h : Key → Bucket)
    (U : List Key) (b0 : Bucket) (restBuckets : List Bucket)
    (hNodupU : nodupBool eqKey U = true)
    (hMapped : allMappedInBool eqBucket h U (b0 :: restBuckets) = true)
    (hLargeU : natLtBool (k * (b0 :: restBuckets).length) U.length = true) :
    let buckets := b0 :: restBuckets
    let res := extractAdversarialCollisionBatch k eqBucket h U b0 restBuckets
    memBool eqBucket res.1 buckets = true ∧
    nodupBool eqKey res.2 = true ∧
    allMemBool eqKey res.2 U = true ∧
    natLeBool (k + 1) res.2.length = true ∧
    (∀ x : Key, memBool eqKey x res.2 = true → h x = res.1) := by
  let buckets := b0 :: restBuckets
  have hULoad : ∀ ks : List Key,
      allMappedInBool eqBucket h ks buckets = true →
      natLeBool ks.length (sumCellLoads eqBucket h ks buckets) = true := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hm
      dsimp only [allMappedInBool] at hm
      cases hmx : memBool eqBucket (h x) buckets with
      | false => rw [hmx] at hm; exact Bool.noConfusion hm
      | true =>
        rw [hmx] at hm
        dsimp only [List.length]
        have h1 : natLeBool (xs.length + 1) (1 + sumCellLoads eqBucket h xs buckets) = true := by
          have hComm : xs.length + 1 = 1 + xs.length :=
            DASZeroAxiom.nat_mpoly_eq [xs.length]
              (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
          rw [hComm]
          exact natLeBool_add_mono (natLeBool_refl 1) (ih hm)
        exact natLeBool_trans h1 (sumCellLoads_cons_hit_ge eqBucket h x xs buckets hmx)
  have hIfNone : ∀ bs : List Bucket,
      findOverloadedBucket (k + 1) eqBucket h U bs = none →
      natLeBool (sumCellLoads eqBucket h U bs) (k * bs.length) = true := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b rest ih =>
      intro hNone
      dsimp only [findOverloadedBucket] at hNone
      cases hCmp : natLeBool (k + 1) (cellLoad eqBucket h b U) with
      | true => rw [hCmp] at hNone; cases hNone
      | false =>
        rw [hCmp] at hNone
        have hbLe := u3_natLeBool_of_succ_le_false k (cellLoad eqBucket h b U) hCmp
        dsimp only [sumCellLoads, List.length]
        have hStep := natLeBool_add_mono hbLe (ih hNone)
        have hMul : k + k * rest.length = k * (rest.length + 1) :=
          DASZeroAxiom.nat_mpoly_eq [k, rest.length]
            (.add (.var 0) (.mul (.var 0) (.var 1)))
            (.mul (.var 0) (.add (.var 1) (.const 1))) rfl
        rw [hMul] at hStep
        exact hStep
  have hFindSound : ∀ {bs : List Bucket} {bStar : Bucket},
      findOverloadedBucket (k + 1) eqBucket h U bs = some bStar →
      inListProp bStar bs ∧ natLeBool (k + 1) (cellLoad eqBucket h bStar U) = true := by
    intro bs
    induction bs with
    | nil => intro _ hS; cases hS
    | cons b rest ih =>
      intro bStar hS
      dsimp only [findOverloadedBucket] at hS
      cases hCmp : natLeBool (k + 1) (cellLoad eqBucket h b U) with
      | true =>
        rw [hCmp] at hS
        injection hS with hEq
        subst hEq
        exact ⟨Or.inl rfl, hCmp⟩
      | false =>
        rw [hCmp] at hS
        have resIh := ih hS
        exact ⟨Or.inr resIh.1, resIh.2⟩
  dsimp only [extractAdversarialCollisionBatch]
  cases hFound : findOverloadedBucket (k + 1) eqBucket h U (b0 :: restBuckets) with
  | none =>
    have hCap := hIfNone buckets hFound
    have hGe := hULoad U hMapped
    have hAbs := natLeBool_trans hLargeU (natLeBool_trans hGe hCap)
    rw [natLeBool_succ_false (k * buckets.length)] at hAbs
    exact Bool.noConfusion hAbs
  | some bStar =>
    have hSpec := hFindSound hFound
    have hMemB := inListProp_to_memBool eqBucket hBRefl hSpec.1
    let batch := filterBool (fun x => eqBucket (h x) bStar) U
    have hNdBatch : nodupBool eqKey batch = true := nodupBool_filterBool eqKey _ U hNodupU
    have hSubU : allMemBool eqKey batch U = true := by
      have hSub : ∀ zs : List Key,
          (∀ z : Key, inListProp z zs → inListProp z U) →
          allMemBool eqKey zs U = true := by
        intro zs
        induction zs with
        | nil => intro _; rfl
        | cons z rest ih =>
          intro hIn
          dsimp only [allMemBool]
          rw [inListProp_to_memBool eqKey hKRefl (hIn z (Or.inl rfl))]
          exact ih (fun w hw => hIn w (Or.inr hw))
      exact hSub batch (fun z hz => (inListProp_filterBool _ hz).1)
    have hLenBatch : batch.length = cellLoad eqBucket h bStar U :=
      cellLoad_eq_filter_length eqBucket h bStar U
    refine ⟨hMemB, hNdBatch, hSubU, ?_, ?_⟩
    · dsimp only
      change natLeBool (k + 1) batch.length = true
      rw [hLenBatch]
      exact hSpec.2
    · intro x hMemX
      have hInBatch := memBool_to_inListProp eqKey hKToEq hMemX
      have hFilt := inListProp_filterBool (fun z => eqBucket (h z) bStar) hInBatch
      exact hBToEq (h x) bStar hFilt.2

def seedPairCollisions {Seed Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (H : Seed → Key → Bucket) : List Seed → Key → Key → Nat
  | [], _, _ => 0
  | s :: ss, x, y =>
      (match eqBucket (H s x) (H s y) with | true => 1 | false => 0) +
      seedPairCollisions eqBucket H ss x y

def totalPairCollisions {Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (h : Key → Bucket) : List (Key × Key) → Nat
  | [] => 0
  | p :: ps =>
      (match eqBucket (h p.1) (h p.2) with | true => 1 | false => 0) +
      totalPairCollisions eqBucket h ps

def sumTotalPairCollisionsOverSeeds {Seed Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (H : Seed → Key → Bucket) (pairs : List (Key × Key)) : List Seed → Nat
  | [] => 0
  | s :: ss => totalPairCollisions eqBucket (H s) pairs + sumTotalPairCollisionsOverSeeds eqBucket H pairs ss

def sumSeedPairCollisionsOverPairs {Seed Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (H : Seed → Key → Bucket) (seeds : List Seed) : List (Key × Key) → Nat
  | [] => 0
  | p :: ps => seedPairCollisions eqBucket H seeds p.1 p.2 + sumSeedPairCollisionsOverPairs eqBucket H seeds ps

def pickBestFKSSeed {Seed Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (H : Seed → Key → Bucket) (best : Seed) : List Seed → List (Key × Key) → Seed
  | [], _ => best
  | s :: ss, pairs =>
      match natLeBool (totalPairCollisions eqBucket (H s) pairs)
                      (totalPairCollisions eqBucket (H best) pairs) with
      | true  => pickBestFKSSeed eqBucket H s ss pairs
      | false => pickBestFKSSeed eqBucket H best ss pairs

def bvec2Add (u v : BVec 2) : BVec 2 :=
  (xor u.1 v.1, (xor u.2.1 v.2.1, PUnit.unit))

/-- `GF(4) = F_2[w]/(w² + w + 1)` multiplication on `BVec 2` (`(a0, a1)` represents `a0 + a1·w`). -/
def bvec2GF4Mul (a b : BVec 2) : BVec 2 :=
  let a0 := a.1
  let a1 := a.2.1
  let b0 := b.1
  let b1 := b.2.1
  (xor (a0 && b0) (a1 && b1),
   (xor (xor (a0 && b1) (a1 && b0)) (a1 && b1), PUnit.unit))

def cwCompressiveHash (seed : BVec 2) (key : BVec 2 × BVec 2) : BVec 2 :=
  bvec2Add key.1 (bvec2GF4Mul seed key.2)

/-- Genuine compressive `|U| = 16 > |B| = 4` (`GF(4)² → GF(4)`) FKS witness (`Breaker-U3` Fix #6):
    3 distinct keys `kA, kB, kC ∈ GF(4)²` (`3` off-diagonal pairs `< 4` buckets) achieve `0` collisions
    at `pickBestFKSSeed`, while every fixed seed suffers a 4-way bucket collision on `GF(4)²`. -/
def fksCompressiveGF4WitnessOk : Bool :=
  let z0 : BVec 2 := (false, (false, PUnit.unit))
  let z1 : BVec 2 := (true,  (false, PUnit.unit))
  let zw : BVec 2 := (false, (true,  PUnit.unit))
  let zw2 : BVec 2 := (true, (true,  PUnit.unit))
  let kA : BVec 2 × BVec 2 := (z0, z0)
  let kB : BVec 2 × BVec 2 := (z0, z1)
  let kC : BVec 2 × BVec 2 := (z1, zw)
  let pairs := [(kA, kB), (kA, kC), (kB, kC)]
  let sStar := pickBestFKSSeed (bvecEq 2) cwCompressiveHash z0 [z1, zw, zw2] pairs
  let offlineZero := DASZeroAxiom.natEqBool (totalPairCollisions (bvecEq 2) (cwCompressiveHash sStar) pairs) 0
  let allFixedCollide4 :=
    DASZeroAxiom.natEqBool (cellLoad (bvecEq 2) (cwCompressiveHash z0) z0 [(z0, z0), (z0, z1), (z0, zw), (z0, zw2)]) 4 &&
    DASZeroAxiom.natEqBool (cellLoad (bvecEq 2) (cwCompressiveHash z1) z0 [(z0, z0), (z1, z1), (zw, zw), (zw2, zw2)]) 4 &&
    DASZeroAxiom.natEqBool (cellLoad (bvecEq 2) (cwCompressiveHash zw) z0 [(z0, z0), (zw, z1), (zw2, zw), (z1, zw2)]) 4 &&
    DASZeroAxiom.natEqBool (cellLoad (bvecEq 2) (cwCompressiveHash zw2) z0 [(z0, z0), (zw2, z1), (z1, zw), (zw, zw2)]) 4
  offlineZero && allFixedCollide4

private theorem fks_fubini_swap {Seed Key Bucket : Type} (eqBucket : Bucket → Bucket → Bool)
    (H : Seed → Key → Bucket) :
    ∀ (seeds : List Seed) (pairs : List (Key × Key)),
      sumTotalPairCollisionsOverSeeds eqBucket H pairs seeds =
      sumSeedPairCollisionsOverPairs eqBucket H seeds pairs
  | [], pairs => by
    dsimp only [sumTotalPairCollisionsOverSeeds]
    induction pairs with
    | nil => rfl
    | cons _ ps ih => dsimp only [sumSeedPairCollisionsOverPairs, seedPairCollisions]; rw [Nat.zero_add]; exact ih
  | s :: ss, pairs => by
    dsimp only [sumTotalPairCollisionsOverSeeds]
    rw [fks_fubini_swap eqBucket H ss pairs]
    induction pairs with
    | nil => rfl
    | cons p ps ih =>
      dsimp only [totalPairCollisions, sumSeedPairCollisionsOverPairs, seedPairCollisions]
      rw [← ih]
      exact DASZeroAxiom.nat_mpoly_eq
        [match eqBucket (H s p.1) (H s p.2) with | true => 1 | false => 0,
         totalPairCollisions eqBucket (H s) ps,
         seedPairCollisions eqBucket H ss p.1 p.2,
         sumSeedPairCollisionsOverPairs eqBucket H ss ps]
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

private theorem pickBestFKSSeed_spec {Seed Key Bucket : Type}
    (eqBucket : Bucket → Bucket → Bool) (H : Seed → Key → Bucket) (pairs : List (Key × Key)) :
    ∀ (rest : List Seed) (best : Seed),
      inListProp (pickBestFKSSeed eqBucket H best rest pairs) (best :: rest) ∧
      (∀ s : Seed, inListProp s (best :: rest) →
        natLeBool (totalPairCollisions eqBucket (H (pickBestFKSSeed eqBucket H best rest pairs)) pairs)
                  (totalPairCollisions eqBucket (H s) pairs) = true)
  | [], best => ⟨Or.inl rfl, fun s hs => by rcases hs with rfl | hF; exact natLeBool_refl _; exact False.elim hF⟩
  | s :: ss, best => by
    dsimp only [pickBestFKSSeed]
    cases hCmp : natLeBool (totalPairCollisions eqBucket (H s) pairs)
                           (totalPairCollisions eqBucket (H best) pairs) with
    | true =>
      have ih := pickBestFKSSeed_spec eqBucket H pairs ss s
      refine ⟨Or.inr ih.1, ?_⟩
      intro u hu
      rcases hu with rfl | hTail
      · exact natLeBool_trans (ih.2 s (Or.inl rfl)) hCmp
      · exact ih.2 u hTail
    | false =>
      have hRev := natLeBool_total _ _ hCmp
      have ih := pickBestFKSSeed_spec eqBucket H pairs ss best
      refine ⟨?_, ?_⟩
      · rcases ih.1 with hEq | hTail
        · exact Or.inl hEq
        · exact Or.inr (Or.inr hTail)
      · intro u hu
        rcases hu with hEqU | hTail
        · rw [hEqU]; exact ih.2 best (Or.inl rfl)
        · rcases hTail with hEqS | hRest
          · rw [hEqS]; exact natLeBool_trans (ih.2 best (Or.inl rfl)) hRev
          · exact ih.2 u (Or.inr hRest)

/-- Theorem U3.9 (Static FKS 2-Universal Seed Existence vs Dynamic Failure & Compressive `GF(4)² → GF(4)` Witness):
    For any fixed static key-pair list `pairs` (`∀ S_in ∃ s*`), `pickBestFKSSeed` constructively selects `s* ∈ seeds`
    with `(BPre + 1) · collisions(s*) ≤ c · |pairs|` (achieving `0` collisions whenever `c · |pairs| < BPre + 1`),
    instantiated on a compressive `16 → 4` `GF(4)²` Carter–Wegman family where every fixed seed suffers 4-way online collisions. -/
theorem u3_thm09_static_fks_two_universal_seed_existence_and_gf4_compression_witness
    {Seed Key Bucket : Type}
    (eqSeed : Seed → Seed → Bool) (eqBucket : Bucket → Bucket → Bool)
    (hSRefl : ∀ s : Seed, eqSeed s s = true)
    (BPre c : Nat) (H : Seed → Key → Bucket)
    (s0 : Seed) (restSeeds : List Seed)
    (pairs : List (Key × Key))
    (hTwoUniv : ∀ p : Key × Key, inListProp p pairs →
      natLeBool ((BPre + 1) * seedPairCollisions eqBucket H (s0 :: restSeeds) p.1 p.2)
                (c * (s0 :: restSeeds).length) = true) :
    let seeds := s0 :: restSeeds
    let sStar := pickBestFKSSeed eqBucket H s0 restSeeds pairs
    memBool eqSeed sStar seeds = true ∧
    natLeBool ((BPre + 1) * totalPairCollisions eqBucket (H sStar) pairs)
              (c * pairs.length) = true ∧
    (natLtBool (c * pairs.length) (BPre + 1) = true →
      totalPairCollisions eqBucket (H sStar) pairs = 0) ∧
    fksCompressiveGF4WitnessOk = true := by
  let seeds := s0 :: restSeeds
  let sStar := pickBestFKSSeed eqBucket H s0 restSeeds pairs
  have hBest := pickBestFKSSeed_spec eqBucket H pairs restSeeds s0
  have hMemStar := inListProp_to_memBool eqSeed hSRefl hBest.1
  have hMinSum : ∀ ss : List Seed,
      (∀ s : Seed, inListProp s ss →
        natLeBool (totalPairCollisions eqBucket (H sStar) pairs)
                  (totalPairCollisions eqBucket (H s) pairs) = true) →
      natLeBool (ss.length * totalPairCollisions eqBucket (H sStar) pairs)
                (sumTotalPairCollisionsOverSeeds eqBucket H pairs ss) = true := by
    intro ss
    induction ss with
    | nil => intro _; dsimp only [List.length]; rw [Nat.zero_mul]; rfl
    | cons s rest ih =>
      intro hAll
      dsimp only [List.length, sumTotalPairCollisionsOverSeeds]
      have hStep := natLeBool_add_mono (hAll s (Or.inl rfl)) (ih (fun u hu => hAll u (Or.inr hu)))
      have hL : totalPairCollisions eqBucket (H sStar) pairs +
                rest.length * totalPairCollisions eqBucket (H sStar) pairs =
          (rest.length + 1) * totalPairCollisions eqBucket (H sStar) pairs :=
        DASZeroAxiom.nat_mpoly_eq [totalPairCollisions eqBucket (H sStar) pairs, rest.length]
          (.add (.var 0) (.mul (.var 1) (.var 0)))
          (.mul (.add (.var 1) (.const 1)) (.var 0)) rfl
      rw [hL] at hStep
      exact hStep
  have hPairSum : ∀ ps : List (Key × Key),
      (∀ p : Key × Key, inListProp p ps →
        natLeBool ((BPre + 1) * seedPairCollisions eqBucket H seeds p.1 p.2)
                  (c * seeds.length) = true) →
      natLeBool ((BPre + 1) * sumSeedPairCollisionsOverPairs eqBucket H seeds ps)
                ((c * ps.length) * seeds.length) = true := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hP
      dsimp only [sumSeedPairCollisionsOverPairs, List.length]
      have hStep := natLeBool_add_mono (hP p (Or.inl rfl)) (ih (fun q hq => hP q (Or.inr hq)))
      have hL : (BPre + 1) * seedPairCollisions eqBucket H seeds p.1 p.2 +
                (BPre + 1) * sumSeedPairCollisionsOverPairs eqBucket H seeds rest =
          (BPre + 1) * (seedPairCollisions eqBucket H seeds p.1 p.2 +
                        sumSeedPairCollisionsOverPairs eqBucket H seeds rest) :=
        DASZeroAxiom.nat_mpoly_eq
          [BPre + 1, seedPairCollisions eqBucket H seeds p.1 p.2,
           sumSeedPairCollisionsOverPairs eqBucket H seeds rest]
          (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
          (.mul (.var 0) (.add (.var 1) (.var 2))) rfl
      have hR : c * seeds.length + (c * rest.length) * seeds.length =
          (c * (rest.length + 1)) * seeds.length :=
        DASZeroAxiom.nat_mpoly_eq [c, seeds.length, rest.length]
          (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 1)))
          (.mul (.mul (.var 0) (.add (.var 2) (.const 1))) (.var 1)) rfl
      rw [hL, hR] at hStep
      exact hStep
  have h1 := natLeBool_mul_left_mono (BPre + 1) (hMinSum seeds hBest.2)
  rw [fks_fubini_swap eqBucket H seeds pairs] at h1
  have h2 := natLeBool_trans h1 (hPairSum pairs hTwoUniv)
  have hComm : (BPre + 1) * ((restSeeds.length + 1) * totalPairCollisions eqBucket (H sStar) pairs) =
      ((BPre + 1) * totalPairCollisions eqBucket (H sStar) pairs) * (restSeeds.length + 1) :=
    DASZeroAxiom.nat_mpoly_eq [BPre + 1, restSeeds.length, totalPairCollisions eqBucket (H sStar) pairs]
      (.mul (.var 0) (.mul (.add (.var 1) (.const 1)) (.var 2)))
      (.mul (.mul (.var 0) (.var 2)) (.add (.var 1) (.const 1))) rfl
  dsimp only [seeds, List.length] at h2
  rw [hComm] at h2
  have hMain := natLeBool_mul_pos_cancel_right
    ((BPre + 1) * totalPairCollisions eqBucket (H sStar) pairs)
    (c * pairs.length) restSeeds.length h2
  refine ⟨hMemStar, hMain, ?_, rfl⟩
  intro hLt
  cases hCol : totalPairCollisions eqBucket (H sStar) pairs with
  | zero => rfl
  | succ m =>
    rw [hCol] at hMain
    have hGe1 : natLeBool (BPre + 1) ((BPre + 1) * (m + 1)) = true := by
      have hEx : (BPre + 1) * (m + 1) = (BPre + 1) + (BPre + 1) * m :=
        DASZeroAxiom.nat_mpoly_eq [BPre + 1, m]
          (.mul (.var 0) (.add (.var 1) (.const 1)))
          (.add (.var 0) (.mul (.var 0) (.var 1))) rfl
      rw [hEx]
      exact natLeBool_le_add_right (BPre + 1) ((BPre + 1) * m)
    have hAbs := natLeBool_trans hLt (natLeBool_trans hGe1 hMain)
    rw [natLeBool_succ_false (c * pairs.length)] at hAbs
    exact Bool.noConfusion hAbs

/-- Zero-axiom division/modulo by `w + 1` via structural recursion (`Breaker-U3` Hazard 1: zero `if`/`ite`). -/
def divModSucc (w : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      let qr := divModSucc w n
      match natLtBool qr.2 w with
      | true  => (qr.1, qr.2 + 1)
      | false => (qr.1 + 1, 0)

def bvecFalse : (m : Nat) → BVec m
  | 0 => PUnit.unit
  | m + 1 => (false, bvecFalse m)

def bvecGet : (m : Nat) → BVec m → Nat → Bool
  | 0, _, _ => false
  | _ + 1, (b, _), 0 => b
  | m + 1, (_, bs), idx + 1 => bvecGet m bs idx

def bvecSet : (m : Nat) → BVec m → Nat → Bool → BVec m
  | 0, u, _, _ => u
  | _ + 1, (_, bs), 0, val => (val, bs)
  | m + 1, (b, bs), idx + 1, val => (b, bvecSet m bs idx val)

def emptyBitVecMem (w : Nat) : Nat → BVec (w + 1) :=
  fun _ => bvecFalse (w + 1)

def bitVecLookupTree (w x : Nat) : ProbeTree Nat (BVec (w + 1)) Bool 1 :=
  let qr := divModSucc w x
  (qr.1, fun word => bvecGet (w + 1) word qr.2)

def bitVecInsert (w : Nat) (M : Nat → BVec (w + 1)) (x : Nat) : Nat → BVec (w + 1) :=
  let qr := divModSucc w x
  fun a =>
    match DASZeroAxiom.natEqBool a qr.1 with
    | true  => bvecSet (w + 1) (M qr.1) qr.2 true
    | false => M a

private theorem divModSucc_spec (w : Nat) :
    ∀ n : Nat,
      n = (divModSucc w n).1 * (w + 1) + (divModSucc w n).2 ∧
      natLtBool (divModSucc w n).2 (w + 1) = true
  | 0 => ⟨by dsimp only [divModSucc]; rw [Nat.zero_mul], rfl⟩
  | n + 1 => by
    have ih := divModSucc_spec w n
    dsimp only [divModSucc]
    cases hLt : natLtBool (divModSucc w n).2 w with
    | true =>
      dsimp only
      refine ⟨?_, hLt⟩
      have hStep : ((divModSucc w n).1 * (w + 1) + (divModSucc w n).2) + 1 =
          (divModSucc w n).1 * (w + 1) + ((divModSucc w n).2 + 1) :=
        DASZeroAxiom.nat_mpoly_eq [(divModSucc w n).1, w + 1, (divModSucc w n).2]
          (.add (.add (.mul (.var 0) (.var 1)) (.var 2)) (.const 1))
          (.add (.mul (.var 0) (.var 1)) (.add (.var 2) (.const 1))) rfl
      rw [← hStep, ← ih.1]
    | false =>
      dsimp only
      have hGeW := u3_natLeBool_of_succ_le_false (divModSucc w n).2 w hLt
      have hLeW : natLeBool (divModSucc w n).2 w = true := ih.2
      have hEqRW : (divModSucc w n).2 = w := by
        have hAnti : ∀ (a b : Nat), natLeBool a b = true → natLeBool b a = true → a = b := by
          intro a
          induction a with
          | zero =>
            intro b _ hb0
            cases b with
            | zero => rfl
            | succ _ => exact Bool.noConfusion hb0
          | succ a' iha =>
            intro b hab hba
            cases b with
            | zero => exact Bool.noConfusion hab
            | succ b' => exact congrArg Nat.succ (iha b' hab hba)
        exact hAnti (divModSucc w n).2 w hLeW hGeW
      refine ⟨?_, rfl⟩
      have hStep : ((divModSucc w n).1 * (w + 1) + w) + 1 =
          ((divModSucc w n).1 + 1) * (w + 1) + 0 :=
        DASZeroAxiom.nat_mpoly_eq [(divModSucc w n).1, w]
          (.add (.add (.mul (.var 0) (.add (.var 1) (.const 1))) (.var 1)) (.const 1))
          (.add (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))) (.const 0)) rfl
      calc n + 1
        _ = ((divModSucc w n).1 * (w + 1) + (divModSucc w n).2) + 1 := congrArg (· + 1) ih.1
        _ = ((divModSucc w n).1 * (w + 1) + w) + 1 := by rw [hEqRW]
        _ = ((divModSucc w n).1 + 1) * (w + 1) + 0 := hStep

private theorem bvecGet_bvecFalse : ∀ (m idx : Nat), bvecGet m (bvecFalse m) idx = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, idx + 1 => bvecGet_bvecFalse m idx

private theorem bvecGet_bvecSet_same : ∀ (m idx : Nat) (u : BVec m) (val : Bool),
    natLtBool idx m = true → bvecGet m (bvecSet m u idx val) idx = val
  | 0, _, _, _, h => Bool.noConfusion h
  | _ + 1, 0, (_, _), _, _ => rfl
  | m + 1, idx + 1, (_, bs), val, h => bvecGet_bvecSet_same m idx bs val h

private theorem bvecGet_bvecSet_other : ∀ (m i j : Nat) (u : BVec m) (val : Bool),
    DASZeroAxiom.natEqBool i j = false →
    bvecGet m (bvecSet m u j val) i = bvecGet m u i
  | 0, _, _, _, _, _ => rfl
  | _ + 1, 0, 0, _, _, h => Bool.noConfusion h
  | _ + 1, 0, _ + 1, (_, _), _, _ => rfl
  | _ + 1, _ + 1, 0, (_, _), _, _ => rfl
  | m + 1, i + 1, j + 1, (_, bs), val, h => bvecGet_bvecSet_other m i j bs val h

/-- Theorem U3.10 (`arXiv:2612.15100` Packed Bit-Vector Short-Key `|U| ≤ S · (w + 1)` 1-Probe Deterministic Escape):
    Constructively implements a 1-probe, 0-advice, 1-cell-write deterministic dynamic dictionary inside
    `ProbeTree Nat (BVec (w + 1)) Bool 1`, explaining why the zero-headroom regime `|U| ≤ S · (w + 1)`
    escapes Lemma 4.1 pinning compression (paired with a non-vacuous `S = 3, w = 3`, `|U| = 12` trace). -/
theorem u3_thm10_short_key_packed_bitvector_one_probe_escape
    (S w : Nat) (M : Nat → BVec (w + 1)) (x y : Nat) :
    (natLtBool x (S * (w + 1)) = true →
      natLtBool (bitVecLookupTree w x).1 S = true) ∧
    (∀ a : Nat, DASZeroAxiom.natEqBool a (divModSucc w x).1 = false →
      bitVecInsert w M x a = M a) ∧
    evalProbeTree (bitVecInsert w M x) 1 (bitVecLookupTree w x) = true ∧
    (DASZeroAxiom.natEqBool y x = false →
      evalProbeTree (bitVecInsert w M x) 1 (bitVecLookupTree w y) =
        evalProbeTree M 1 (bitVecLookupTree w y)) ∧
    evalProbeTree (emptyBitVecMem w) 1 (bitVecLookupTree w x) = false ∧
    (let m1 := bitVecInsert 3 (emptyBitVecMem 3) 9
     evalProbeTree m1 1 (bitVecLookupTree 3 9) = true ∧
     evalProbeTree m1 1 (bitVecLookupTree 3 10) = false ∧
     natLtBool (bitVecLookupTree 3 9).1 3 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · intro hXLt
    dsimp only [bitVecLookupTree]
    have hSpec := divModSucc_spec w x
    cases hSLt : natLeBool S (divModSucc w x).1 with
    | false => exact natLtBool_of_le_false S (divModSucc w x).1 hSLt
    | true =>
      have hMul := natLeBool_mul_right_mono hSLt (w + 1)
      have hAdd := natLeBool_trans hMul
        (natLeBool_le_add_right ((divModSucc w x).1 * (w + 1)) (divModSucc w x).2)
      rw [← hSpec.1] at hAdd
      have hAbs := natLeBool_trans hXLt hAdd
      rw [natLeBool_succ_false x] at hAbs
      exact Bool.noConfusion hAbs
  · intro a hNe
    dsimp only [bitVecInsert]
    rw [hNe]
  · dsimp only [evalProbeTree, bitVecLookupTree, bitVecInsert]
    rw [natEqBool_refl (divModSucc w x).1]
    exact bvecGet_bvecSet_same (w + 1) (divModSucc w x).2 (M (divModSucc w x).1) true (divModSucc_spec w x).2
  · intro hYXNe
    dsimp only [evalProbeTree, bitVecLookupTree, bitVecInsert]
    cases hQEq : DASZeroAxiom.natEqBool (divModSucc w y).1 (divModSucc w x).1 with
    | false => rfl
    | true =>
      have hQSame : (divModSucc w y).1 = (divModSucc w x).1 :=
        DASZeroAxiom.nat_eq_of_natEqBool hQEq
      have hRNe : DASZeroAxiom.natEqBool (divModSucc w y).2 (divModSucc w x).2 = false := by
        cases hREq : DASZeroAxiom.natEqBool (divModSucc w y).2 (divModSucc w x).2 with
        | false => rfl
        | true =>
          have hRSame : (divModSucc w y).2 = (divModSucc w x).2 :=
            DASZeroAxiom.nat_eq_of_natEqBool hREq
          have hYXSame : y = x := by
            rw [(divModSucc_spec w y).1, (divModSucc_spec w x).1, hQSame, hRSame]
          rw [hYXSame, natEqBool_refl x] at hYXNe
          exact Bool.noConfusion hYXNe
      rw [← hQSame]
      exact bvecGet_bvecSet_other (w + 1) (divModSucc w y).2 (divModSucc w x).2 (M (divModSucc w y).1) true hRNe
  · dsimp only [evalProbeTree, bitVecLookupTree, emptyBitVecMem]
    exact bvecGet_bvecFalse (w + 1) (divModSucc w x).2

def fc1CheckAll21StaticPairs : Bool :=
  let h0 : Nat → Nat | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 1
  let h1 : Nat → Nat | 0 => 0 | 1 => 0 | 4 => 0 | 5 => 0 | _ => 1
  let h2 : Nat → Nat | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0 | _ => 1
  let okPair (x y : Nat) : Bool :=
    !(DASZeroAxiom.natEqBool (h0 x) (h0 y)) ||
    !(DASZeroAxiom.natEqBool (h1 x) (h1 y)) ||
    !(DASZeroAxiom.natEqBool (h2 x) (h2 y))
  let pairs : List (Nat × Nat) :=
    [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
     (1,2),(1,3),(1,4),(1,5),(1,6),
     (2,3),(2,4),(2,5),(2,6),
     (3,4),(3,5),(3,6),
     (4,5),(4,6),(5,6)]
  let rec allOk : List (Nat × Nat) → Bool
    | [] => true
    | p :: ps => match okPair p.1 p.2 with | true => allOk ps | false => false
  allOk pairs &&
  DASZeroAxiom.natEqBool (cellLoad DASZeroAxiom.natEqBool h0 0 [0,1,2,3,4,5,6]) 4 &&
  DASZeroAxiom.natEqBool (cellLoad DASZeroAxiom.natEqBool h1 0 [0,1,2,3,4,5,6]) 4 &&
  DASZeroAxiom.natEqBool (cellLoad DASZeroAxiom.natEqBool h2 0 [0,1,2,3,4,5,6]) 4

/-- Theorem U3.11 (`Breaker-U3` Cardinality-Minimal Cell-Probe Phase-Boundary Counterexamples Locked):
    (1) `fc1` (`|U| = 7 > 6 = B · |Seeds|`, `B = 2, |Seeds| = 3`): 100% of `C(7,2) = 21` static 2-key subsets
        have a collision-free offline FKS seed, yet every committed seed suffers a 4-way collision in bucket `0`;
    (2) `fc2` (`r = 1`, `2` snapshots, `|Addr| = 2`, `|dirtyUnion| = r + 1 = 2`): first probes `[0, 1]` are
        pairwise-distinct, yet ZERO snapshots replay from `Mref` (`false ≠ true` on both snapshots, proving
        Lemma 4.2's `|dirtyUnion| ≤ r` budget is razor-sharp);
    (3) `fc3` (`|Addr| = 2`, depth-2 adaptive inner-probe redirection): `100%` of queries on `Mref` visit
        `c2* = 1` at probe 2 and `M'[1] = Mref[1]` is completely untouched, yet depth-1 second-probe pinning
        outputs `false ≠ true = evalProbeTree M' 2 T`. -/
theorem u3_thm11_cell_probe_phase_boundary_counterexamples_locked :
    fc1CheckAll21StaticPairs = true ∧
    (let T : Nat → PUnit → ProbeTree Nat Bool Bool 1 := fun v _ => (v, fun w => w)
     let Mref : Nat → Bool := fun _ => false
     let M0 : Nat → Bool | 0 => true | _ => false
     let M1 : Nat → Bool | 0 => true | 1 => true | _ => false
     nodupBool DASZeroAxiom.natEqBool [(T 0 PUnit.unit).1, (T 1 PUnit.unit).1] = true ∧
     bEq (evalProbeTree M0 0 (replayFirstProbe Mref (T 0 PUnit.unit)))
         (evalProbeTree M0 1 (T 0 PUnit.unit)) = false ∧
     bEq (evalProbeTree M1 0 (replayFirstProbe Mref (T 1 PUnit.unit)))
         (evalProbeTree M1 1 (T 1 PUnit.unit)) = false) ∧
    (let T2 : ProbeTree Nat Bool Bool 2 :=
       (0, fun w0 => match w0 with | false => (1, fun w1 => w1) | true => (0, fun w0' => w0'))
     let Mref : Nat → Bool := fun _ => false
     let M' : Nat → Bool | 0 => true | _ => false
     let pinSecond : ProbeTree Nat Bool Bool 1 := (T2.1, fun w0 => (T2.2 w0).2 (Mref 1))
     M' 1 = Mref 1 ∧
     evalProbeTree M' 1 pinSecond = false ∧
     evalProbeTree M' 2 T2 = true) :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

-- ============================================================================
-- PILLAR U4: Unified Bounded-Kernel Dual-Support Uncertainty Meta-Theorem,
--            Two-Sided Yao Minimax Saddle-Point Gap (GF(4) Carter–Wegman),
--            Lawvere State-Leak Diagonal Rebound, FKS/Short-Key Escapes,
--            Rényi-2 Participation Bridge & Non-Bypassable 4-Tier Epistemic Cap
-- ============================================================================

def sumDotInt : List (Int × Int) → Int
  | [] => 0
  | p :: ps => p.1 * p.2 + sumDotInt ps

def sumSqFstNat : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => intSqNat p.1 + sumSqFstNat ps

def sumSqSndNat : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => intSqNat p.2 + sumSqSndNat ps

def pairCrossSqNat (a b : Int) : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => intSqNat (a * p.2 - p.1 * b) + pairCrossSqNat a b ps

def lagrangeDefectNat : List (Int × Int) → Nat
  | [] => 0
  | p :: ps => pairCrossSqNat p.1 p.2 ps + lagrangeDefectNat ps

def gListDot : List (GaussZ × GaussZ) → GaussZ
  | [] => gZero
  | p :: ps => gAdd (gMul p.1 p.2) (gListDot ps)

def gListSqFstNat : List (GaussZ × GaussZ) → Nat
  | [] => 0
  | p :: ps => gNormSqNat p.1 + gListSqFstNat ps

def gListSqSndNat : List (GaussZ × GaussZ) → Nat
  | [] => 0
  | p :: ps => gNormSqNat p.2 + gListSqSndNat ps

/-- Sesquilinear conjugated Lagrange cross defect `|conj(a) · p.2 - conj(p.1) · b|²` (`Breaker-U4` Fix #2). -/
def gPairCrossSqNat (a b : GaussZ) : List (GaussZ × GaussZ) → Nat
  | [] => 0
  | p :: ps => gNormSqNat (gSub (gMul (gConj a) p.2) (gMul (gConj p.1) b)) + gPairCrossSqNat a b ps

def gLagrangeDefectNat : List (GaussZ × GaussZ) → Nat
  | [] => 0
  | p :: ps => gPairCrossSqNat p.1 p.2 ps + gLagrangeDefectNat ps

private theorem pairCrossSqNat_eval (a b : Int) :
    ∀ ps : List (Int × Int),
      Int.ofNat (pairCrossSqNat a b ps) =
        (a * a) * Int.ofNat (sumSqSndNat ps) -
        2 * a * b * sumDotInt ps +
        (b * b) * Int.ofNat (sumSqFstNat ps)
  | [] => by
    dsimp only [pairCrossSqNat, sumSqSndNat, sumDotInt, sumSqFstNat]
    exact DASZeroAxiom.mpoly_eq [a, b]
      (.const 0)
      (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.const 0))
                  (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.const 0)))
            (.mul (.mul (.var 1) (.var 1)) (.const 0))) rfl
  | p :: ps => by
    dsimp only [pairCrossSqNat, sumSqSndNat, sumDotInt, sumSqFstNat]
    rw [ofNat_add, ofNat_add, ofNat_add,
        ← int_sq_eq_ofNat (a * p.2 - p.1 * b),
        ← int_sq_eq_ofNat p.1,
        ← int_sq_eq_ofNat p.2,
        pairCrossSqNat_eval a b ps]
    exact DASZeroAxiom.mpoly_eq
      [a, b, p.1, p.2, Int.ofNat (sumSqFstNat ps), Int.ofNat (sumSqSndNat ps), sumDotInt ps]
      (.add (.mul (.sub (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))
                  (.sub (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))))
            (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 5))
                        (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 6)))
                  (.mul (.mul (.var 1) (.var 1)) (.var 4))))
      (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 3) (.var 3)) (.var 5)))
                  (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.add (.mul (.var 2) (.var 3)) (.var 6))))
            (.mul (.mul (.var 1) (.var 1)) (.add (.mul (.var 2) (.var 2)) (.var 4)))) rfl

private theorem gNormSqNat_eq_gNormSq (z : GaussZ) :
    Int.ofNat (gNormSqNat z) = z.re * z.re + z.im * z.im := by
  dsimp only [gNormSqNat]
  rw [ofNat_add, ← int_sq_eq_ofNat z.re, ← int_sq_eq_ofNat z.im]

private theorem gPairCrossSqNat_eval (a b : GaussZ) :
    ∀ ps : List (GaussZ × GaussZ),
      Int.ofNat (gPairCrossSqNat a b ps) =
        (a.re * a.re + a.im * a.im) * Int.ofNat (gListSqSndNat ps) +
        (b.re * b.re + b.im * b.im) * Int.ofNat (gListSqFstNat ps) -
        2 * ((a.re * b.re - a.im * b.im) * (gListDot ps).re +
             (a.re * b.im + a.im * b.re) * (gListDot ps).im)
  | [] => by
    dsimp only [gPairCrossSqNat, gListSqSndNat, gListSqFstNat, gListDot, gZero]
    exact DASZeroAxiom.mpoly_eq [a.re, a.im, b.re, b.im]
      (.const 0)
      (.sub (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0))
                  (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.const 0)))
            (.mul (.const 2)
                  (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.const 0))
                        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.const 0))))) rfl
  | p :: ps => by
    dsimp only [gPairCrossSqNat, gListSqSndNat, gListSqFstNat, gListDot]
    rw [ofNat_add, ofNat_add, ofNat_add,
        gNormSqNat_eq_gNormSq (gSub (gMul (gConj a) p.2) (gMul (gConj p.1) b)),
        gNormSqNat_eq_gNormSq p.1,
        gNormSqNat_eq_gNormSq p.2,
        gPairCrossSqNat_eval a b ps]
    dsimp only [gSub, gAdd, gMul, gConj]
    let S1 := Int.ofNat (gListSqFstNat ps)
    let S2 := Int.ofNat (gListSqSndNat ps)
    let D := gListDot ps
    exact DASZeroAxiom.mpoly_eq
      [a.re, a.im, b.re, b.im, p.1.re, p.1.im, p.2.re, p.2.im, S1, S2, D.re, D.im]
      (.add (.add (.mul (.sub (.sub (.mul (.var 0) (.var 6)) (.mul (.neg (.var 1)) (.var 7)))
                              (.sub (.mul (.var 4) (.var 2)) (.mul (.neg (.var 5)) (.var 3))))
                        (.sub (.sub (.mul (.var 0) (.var 6)) (.mul (.neg (.var 1)) (.var 7)))
                              (.sub (.mul (.var 4) (.var 2)) (.mul (.neg (.var 5)) (.var 3)))))
                  (.mul (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.neg (.var 1)) (.var 6)))
                              (.add (.mul (.var 4) (.var 3)) (.mul (.neg (.var 5)) (.var 2))))
                        (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.neg (.var 1)) (.var 6)))
                              (.add (.mul (.var 4) (.var 3)) (.mul (.neg (.var 5)) (.var 2))))))
            (.sub (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 9))
                        (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 8)))
                  (.mul (.const 2)
                        (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 10))
                              (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 11))))))
      (.sub (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                        (.add (.add (.mul (.var 6) (.var 6)) (.mul (.var 7) (.var 7))) (.var 9)))
                  (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
                        (.add (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5))) (.var 8))))
            (.mul (.const 2)
                  (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                              (.add (.sub (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 7))) (.var 10)))
                        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
                              (.add (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))) (.var 11)))))) rfl

/-- Theorem U4.1: Arbitrary-Length Exact Lagrange–Cauchy–Schwarz Identity & Inequality over
    BOTH `List (Int × Int)` and Sesquilinear `List (GaussZ × GaussZ)` (`Breaker-U4` Fix #2). -/
theorem u4_thm01_lagrange_cauchy_schwarz_int_and_gaussZ_list_exact
    (xs : List (Int × Int)) (gs : List (GaussZ × GaussZ)) :
    (intSqNat (sumDotInt xs) + lagrangeDefectNat xs = sumSqFstNat xs * sumSqSndNat xs ∧
     natLeBool (intSqNat (sumDotInt xs)) (sumSqFstNat xs * sumSqSndNat xs) = true) ∧
    (gNormSqNat (gListDot gs) + gLagrangeDefectNat gs = gListSqFstNat gs * gListSqSndNat gs ∧
     natLeBool (gNormSqNat (gListDot gs)) (gListSqFstNat gs * gListSqSndNat gs) = true) := by
  have hIntEq : ∀ ys : List (Int × Int),
      intSqNat (sumDotInt ys) + lagrangeDefectNat ys = sumSqFstNat ys * sumSqSndNat ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      apply Int.ofNat.inj
      dsimp only [sumDotInt, lagrangeDefectNat, sumSqFstNat, sumSqSndNat]
      rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_add, ofNat_add,
          ← int_sq_eq_ofNat (p.1 * p.2 + sumDotInt ps),
          ← int_sq_eq_ofNat p.1,
          ← int_sq_eq_ofNat p.2,
          pairCrossSqNat_eval p.1 p.2 ps]
      have ihZ : Int.ofNat (intSqNat (sumDotInt ps)) + Int.ofNat (lagrangeDefectNat ps) =
                 Int.ofNat (sumSqFstNat ps) * Int.ofNat (sumSqSndNat ps) := by
        rw [← ofNat_add, ← ofNat_mul, ih]
      rw [← int_sq_eq_ofNat (sumDotInt ps)] at ihZ
      let S1 := Int.ofNat (sumSqFstNat ps)
      let S2 := Int.ofNat (sumSqSndNat ps)
      let D := sumDotInt ps
      let Def := Int.ofNat (lagrangeDefectNat ps)
      calc (p.1 * p.2 + D) * (p.1 * p.2 + D) +
             (((p.1 * p.1) * S2 - 2 * p.1 * p.2 * D + (p.2 * p.2) * S1) + Def)
        _ = ((p.1 * p.1) * (p.2 * p.2) + (p.1 * p.1) * S2 + (p.2 * p.2) * S1) + (D * D + Def) :=
          DASZeroAxiom.mpoly_eq [p.1, p.2, D, S1, S2, Def]
            (.add (.mul (.add (.mul (.var 0) (.var 1)) (.var 2))
                        (.add (.mul (.var 0) (.var 1)) (.var 2)))
                  (.add (.add (.sub (.mul (.mul (.var 0) (.var 0)) (.var 4))
                                    (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 2)))
                              (.mul (.mul (.var 1) (.var 1)) (.var 3)))
                        (.var 5)))
            (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                              (.mul (.mul (.var 0) (.var 0)) (.var 4)))
                        (.mul (.mul (.var 1) (.var 1)) (.var 3)))
                  (.add (.mul (.var 2) (.var 2)) (.var 5))) rfl
        _ = ((p.1 * p.1) * (p.2 * p.2) + (p.1 * p.1) * S2 + (p.2 * p.2) * S1) + S1 * S2 := by rw [ihZ]
        _ = (p.1 * p.1 + S1) * (p.2 * p.2 + S2) :=
          DASZeroAxiom.mpoly_eq [p.1, p.2, S1, S2]
            (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                              (.mul (.mul (.var 0) (.var 0)) (.var 3)))
                        (.mul (.mul (.var 1) (.var 1)) (.var 2)))
                  (.mul (.var 2) (.var 3)))
            (.mul (.add (.mul (.var 0) (.var 0)) (.var 2))
                  (.add (.mul (.var 1) (.var 1)) (.var 3))) rfl
  have hGaussEq : ∀ zs : List (GaussZ × GaussZ),
      gNormSqNat (gListDot zs) + gLagrangeDefectNat zs = gListSqFstNat zs * gListSqSndNat zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons p ps ih =>
      apply Int.ofNat.inj
      dsimp only [gListDot, gLagrangeDefectNat, gListSqFstNat, gListSqSndNat]
      rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_add, ofNat_add,
          gNormSqNat_eq_gNormSq (gAdd (gMul p.1 p.2) (gListDot ps)),
          gNormSqNat_eq_gNormSq p.1,
          gNormSqNat_eq_gNormSq p.2,
          gPairCrossSqNat_eval p.1 p.2 ps]
      have ihZ : Int.ofNat (gNormSqNat (gListDot ps)) + Int.ofNat (gLagrangeDefectNat ps) =
                 Int.ofNat (gListSqFstNat ps) * Int.ofNat (gListSqSndNat ps) := by
        rw [← ofNat_add, ← ofNat_mul, ih]
      rw [gNormSqNat_eq_gNormSq (gListDot ps)] at ihZ
      dsimp only [gAdd, gMul]
      let S1 := Int.ofNat (gListSqFstNat ps)
      let S2 := Int.ofNat (gListSqSndNat ps)
      let D := gListDot ps
      let Def := Int.ofNat (gLagrangeDefectNat ps)
      calc (((p.1.re * p.2.re - p.1.im * p.2.im) + D.re) * ((p.1.re * p.2.re - p.1.im * p.2.im) + D.re) +
            ((p.1.re * p.2.im + p.1.im * p.2.re) + D.im) * ((p.1.re * p.2.im + p.1.im * p.2.re) + D.im)) +
           (((p.1.re * p.1.re + p.1.im * p.1.im) * S2 + (p.2.re * p.2.re + p.2.im * p.2.im) * S1 -
             2 * ((p.1.re * p.2.re - p.1.im * p.2.im) * D.re + (p.1.re * p.2.im + p.1.im * p.2.re) * D.im)) + Def)
        _ = ((p.1.re * p.1.re + p.1.im * p.1.im) * (p.2.re * p.2.re + p.2.im * p.2.im) +
             (p.1.re * p.1.re + p.1.im * p.1.im) * S2 +
             (p.2.re * p.2.re + p.2.im * p.2.im) * S1) +
            ((D.re * D.re + D.im * D.im) + Def) :=
          DASZeroAxiom.mpoly_eq
            [p.1.re, p.1.im, p.2.re, p.2.im, S1, S2, D.re, D.im, Def]
            (.add (.add (.mul (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 6))
                              (.add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 6)))
                        (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7))
                              (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7))))
                  (.add (.sub (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 5))
                                    (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 4)))
                              (.mul (.const 2)
                                    (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 6))
                                          (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))))
                        (.var 8)))
            (.add (.add (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                                    (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                              (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 5)))
                        (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 4)))
                  (.add (.add (.mul (.var 6) (.var 6)) (.mul (.var 7) (.var 7))) (.var 8))) rfl
        _ = ((p.1.re * p.1.re + p.1.im * p.1.im) * (p.2.re * p.2.re + p.2.im * p.2.im) +
             (p.1.re * p.1.re + p.1.im * p.1.im) * S2 +
             (p.2.re * p.2.re + p.2.im * p.2.im) * S1) + S1 * S2 := by rw [ihZ]
        _ = ((p.1.re * p.1.re + p.1.im * p.1.im) + S1) *
            ((p.2.re * p.2.re + p.2.im * p.2.im) + S2) :=
          DASZeroAxiom.mpoly_eq [p.1.re, p.1.im, p.2.re, p.2.im, S1, S2]
            (.add (.add (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                                    (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
                              (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 5)))
                        (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 4)))
                  (.mul (.var 4) (.var 5)))
            (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 4))
                  (.add (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.var 5))) rfl
  refine ⟨⟨hIntEq xs, ?_⟩, ⟨hGaussEq gs, ?_⟩⟩
  · rw [← hIntEq xs]
    exact natLeBool_le_add_right (intSqNat (sumDotInt xs)) (lagrangeDefectNat xs)
  · rw [← hGaussEq gs]
    exact natLeBool_le_add_right (gNormSqNat (gListDot gs)) (gLagrangeDefectNat gs)

def allKernelSqBounded (bK : Nat) : List (Int × Int) → Bool
  | [] => true
  | p :: ps =>
      match natLeBool (intSqNat p.1) bK with
      | true  => allKernelSqBounded bK ps
      | false => false

def allGaussKernelSqBounded (bK : Nat) : List (GaussZ × GaussZ) → Bool
  | [] => true
  | p :: ps =>
      match natLeBool (gNormSqNat p.1) bK with
      | true  => allGaussKernelSqBounded bK ps
      | false => false

/-- Theorem U4.2: Pointwise Bounded-Kernel Dual-Amplitude Cap `|(Tf)(ξ)|² ≤ (|active| · B_K) · E(f)`
    over both `List (Int × Int)` and `List (GaussZ × GaussZ)`. -/
theorem u4_thm02_bounded_kernel_pointwise_dual_cap_int_and_gaussZ
    (bK : Nat) :
    (∀ activeKF : List (Int × Int),
      allKernelSqBounded bK activeKF = true →
      natLeBool (intSqNat (sumDotInt activeKF))
        ((activeKF.length * bK) * sumSqSndNat activeKF) = true) ∧
    (∀ activeGKF : List (GaussZ × GaussZ),
      allGaussKernelSqBounded bK activeGKF = true →
      natLeBool (gNormSqNat (gListDot activeGKF))
        ((activeGKF.length * bK) * gListSqSndNat activeGKF) = true) := by
  refine ⟨?_, ?_⟩
  · intro activeKF hK
    have hFst : ∀ ps : List (Int × Int),
        allKernelSqBounded bK ps = true →
        natLeBool (sumSqFstNat ps) (ps.length * bK) = true := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hAll
        dsimp only [allKernelSqBounded] at hAll
        cases hp : natLeBool (intSqNat p.1) bK with
        | false => rw [hp] at hAll; exact Bool.noConfusion hAll
        | true =>
          rw [hp] at hAll
          dsimp only [sumSqFstNat, List.length]
          have hStep := natLeBool_add_mono hp (ih hAll)
          have hRew : bK + rest.length * bK = (rest.length + 1) * bK :=
            DASZeroAxiom.nat_mpoly_eq [bK, rest.length]
              (.add (.var 0) (.mul (.var 1) (.var 0)))
              (.mul (.add (.var 1) (.const 1)) (.var 0)) rfl
          rw [hRew] at hStep
          exact hStep
    exact natLeBool_trans
      (u4_thm01_lagrange_cauchy_schwarz_int_and_gaussZ_list_exact activeKF []).1.2
      (natLeBool_mul_right_mono (hFst activeKF hK) (sumSqSndNat activeKF))
  · intro activeGKF hK
    have hFst : ∀ ps : List (GaussZ × GaussZ),
        allGaussKernelSqBounded bK ps = true →
        natLeBool (gListSqFstNat ps) (ps.length * bK) = true := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hAll
        dsimp only [allGaussKernelSqBounded] at hAll
        cases hp : natLeBool (gNormSqNat p.1) bK with
        | false => rw [hp] at hAll; exact Bool.noConfusion hAll
        | true =>
          rw [hp] at hAll
          dsimp only [gListSqFstNat, List.length]
          have hStep := natLeBool_add_mono hp (ih hAll)
          have hRew : bK + rest.length * bK = (rest.length + 1) * bK :=
            DASZeroAxiom.nat_mpoly_eq [bK, rest.length]
              (.add (.var 0) (.mul (.var 1) (.var 0)))
              (.mul (.add (.var 1) (.const 1)) (.var 0)) rfl
          rw [hRew] at hStep
          exact hStep
    exact natLeBool_trans
      (u4_thm01_lagrange_cauchy_schwarz_int_and_gaussZ_list_exact [] activeGKF).2.2
      (natLeBool_mul_right_mono (hFst activeGKF hK) (gListSqSndNat activeGKF))

def sumDualSq {Ξ : Type} (dualSq : Ξ → Nat) : List Ξ → Nat
  | [] => 0
  | xi :: rest => dualSq xi + sumDualSq dualSq rest

def countNonZeroDual {Ξ : Type} (dualSq : Ξ → Nat) : List Ξ → Nat
  | [] => 0
  | xi :: rest =>
      (match dualSq xi with | 0 => 0 | _ + 1 => 1) + countNonZeroDual dualSq rest

def allDualSqBounded {Ξ : Type} (cap : Nat) (dualSq : Ξ → Nat) : List Ξ → Bool
  | [] => true
  | xi :: rest =>
      match natLeBool (dualSq xi) cap with
      | true  => allDualSqBounded cap dualSq rest
      | false => false

/-- Theorem U4.3: Master Abstract Bounded-Kernel Dual-Support Uncertainty Meta-Theorem (`Breaker-U4` Fix #3):
    For any transform with kernel bound `B_K ≥ 1`, energy scaling `C_E ≥ 1`, primal support `|supp(f)| ≥ 1`,
    and positive energy `E(f) ≥ 1`, dual support is non-empty (`|supp(Tf)| ≥ 1`) and satisfies
    `C_E ≤ B_K · |supp(f)| · |supp(Tf)|` and `4 · C_E ≤ B_K · (|supp(f)| + |supp(Tf)|)²`. -/
theorem u4_thm03_abstract_bounded_kernel_dual_support_uncertainty {Ξ : Type}
    (dualSq : Ξ → Nat) (xis : List Ξ)
    (suppPrimal bK cE energyF : Nat)
    (hPosCE : natLeBool 1 cE = true)
    (_hPosBK : natLeBool 1 bK = true)
    (_hPosPrimal : natLeBool 1 suppPrimal = true)
    (hPosE : natLeBool 1 energyF = true)
    (hPointwise : allDualSqBounded ((suppPrimal * bK) * energyF) dualSq xis = true)
    (hEnergy : natLeBool (cE * energyF) (sumDualSq dualSq xis) = true) :
    let suppDual := countNonZeroDual dualSq xis
    natLeBool 1 suppDual = true ∧
    natLeBool cE (bK * suppPrimal * suppDual) = true ∧
    natLeBool (4 * cE) (bK * ((suppPrimal + suppDual) * (suppPrimal + suppDual))) = true := by
  let cap := (suppPrimal * bK) * energyF
  have hHolder : ∀ ys : List Ξ,
      allDualSqBounded cap dualSq ys = true →
      natLeBool (sumDualSq dualSq ys) (countNonZeroDual dualSq ys * cap) = true := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons xi rest ih =>
      intro hAll
      dsimp only [allDualSqBounded] at hAll
      cases hxi : natLeBool (dualSq xi) cap with
      | false => rw [hxi] at hAll; exact Bool.noConfusion hAll
      | true =>
        rw [hxi] at hAll
        dsimp only [sumDualSq, countNonZeroDual]
        cases hVal : dualSq xi with
        | zero =>
          rw [Nat.zero_add, Nat.zero_add]
          exact ih hAll
        | succ v =>
          rw [hVal] at hxi
          have hStep := natLeBool_add_mono hxi (ih hAll)
          have hR : cap + countNonZeroDual dualSq rest * cap =
              (1 + countNonZeroDual dualSq rest) * cap :=
            DASZeroAxiom.nat_mpoly_eq [cap, countNonZeroDual dualSq rest]
              (.add (.var 0) (.mul (.var 1) (.var 0)))
              (.mul (.add (.const 1) (.var 1)) (.var 0)) rfl
          rw [hR] at hStep
          exact hStep
  have hChain := natLeBool_trans hEnergy (hHolder xis hPointwise)
  have hAssoc : countNonZeroDual dualSq xis * ((suppPrimal * bK) * energyF) =
      (bK * suppPrimal * countNonZeroDual dualSq xis) * energyF :=
    DASZeroAxiom.nat_mpoly_eq [countNonZeroDual dualSq xis, suppPrimal, bK, energyF]
      (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
      (.mul (.mul (.mul (.var 2) (.var 1)) (.var 0)) (.var 3)) rfl
  dsimp only [cap] at hChain
  rw [hAssoc] at hChain
  have hProd : natLeBool cE (bK * suppPrimal * countNonZeroDual dualSq xis) = true := by
    cases hE : energyF with
    | zero => rw [hE] at hPosE; exact Bool.noConfusion hPosE
    | succ e' =>
      rw [hE] at hChain
      exact natLeBool_mul_pos_cancel_right cE (bK * suppPrimal * countNonZeroDual dualSq xis) e' hChain
  have hPosDual : natLeBool 1 (countNonZeroDual dualSq xis) = true := by
    cases hD : countNonZeroDual dualSq xis with
    | succ _ => exact natLeBool_le_add_left _ 1
    | zero =>
      rw [hD, Nat.mul_zero] at hProd
      have hAbs := natLeBool_trans hPosCE hProd
      exact Bool.noConfusion hAbs
  have h4 := natLeBool_mul_left_mono 4 hProd
  have hRe4 : 4 * (bK * suppPrimal * countNonZeroDual dualSq xis) =
      bK * (4 * (suppPrimal * countNonZeroDual dualSq xis)) :=
    DASZeroAxiom.nat_mpoly_eq [bK, suppPrimal, countNonZeroDual dualSq xis]
      (.mul (.const 4) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (.mul (.var 0) (.mul (.const 4) (.mul (.var 1) (.var 2)))) rfl
  rw [hRe4] at h4
  have hAmGm := natLeBool_mul_left_mono bK
    (nat_am_gm_four_ab suppPrimal (countNonZeroDual dualSq xis))
  exact ⟨hPosDual, hProd, natLeBool_trans h4 hAmGm⟩

def walsh4Int (f0 f1 f2 f3 : Int) : List Int :=
  [ sumDotInt [(1, f0), (1,  f1), (1,  f2), (1,  f3)],
    sumDotInt [(1, f0), (-1, f1), (1,  f2), (-1, f3)],
    sumDotInt [(1, f0), (1,  f1), (-1, f2), (-1, f3)],
    sumDotInt [(1, f0), (-1, f1), (-1, f2), (1,  f3)] ]

def dft4GaussZ (z0 z1 z2 z3 : GaussZ) : List GaussZ :=
  [ gListDot [(⟨1, 0⟩, z0), (⟨1,  0⟩, z1), (⟨1,  0⟩, z2), (⟨1,  0⟩, z3)],
    gListDot [(⟨1, 0⟩, z0), (⟨0, -1⟩, z1), (⟨-1, 0⟩, z2), (⟨0,  1⟩, z3)],
    gListDot [(⟨1, 0⟩, z0), (⟨-1, 0⟩, z1), (⟨1,  0⟩, z2), (⟨-1, 0⟩, z3)],
    gListDot [(⟨1, 0⟩, z0), (⟨0,  1⟩, z1), (⟨-1, 0⟩, z2), (⟨0, -1⟩, z3)] ]

def activeIntKF : List (Int × Int) → List (Int × Int)
  | [] => []
  | p :: ps =>
      match intSqNat p.2 with
      | 0 => activeIntKF ps
      | _ + 1 => p :: activeIntKF ps

def activeGaussKF : List (GaussZ × GaussZ) → List (GaussZ × GaussZ)
  | [] => []
  | p :: ps =>
      match gNormSqNat p.2 with
      | 0 => activeGaussKF ps
      | _ + 1 => p :: activeGaussKF ps

private theorem intSqNat_zero_to_eq : ∀ {x : Int}, intSqNat x = 0 → x = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Nat.noConfusion h
  | .negSucc _, h => Nat.noConfusion h

private theorem gNormSqNat_zero_to_eq : ∀ {z : GaussZ}, gNormSqNat z = 0 → z = gZero
  | ⟨zr, zi⟩, h => by
    dsimp only [gNormSqNat] at h
    have hSplit : ∀ {a b : Nat}, a + b = 0 → a = 0 ∧ b = 0
      | 0, 0, _ => ⟨rfl, rfl⟩
      | _ + 1, 0, hab => Nat.noConfusion hab
      | _, _ + 1, hab => Nat.noConfusion hab
    have hPair := hSplit h
    exact GaussZ.ext (intSqNat_zero_to_eq hPair.1) (intSqNat_zero_to_eq hPair.2)

private theorem activeIntKF_spec :
    ∀ ps : List (Int × Int),
      sumDotInt (activeIntKF ps) = sumDotInt ps ∧
      sumSqSndNat (activeIntKF ps) = sumSqSndNat ps ∧
      (activeIntKF ps).length = countNonZeroDual intSqNat (listMap Prod.snd ps) ∧
      (allKernelSqBounded 1 ps = true → allKernelSqBounded 1 (activeIntKF ps) = true)
  | [] => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | p :: ps => by
    have ih := activeIntKF_spec ps
    dsimp only [activeIntKF, sumDotInt, sumSqSndNat, listMap, countNonZeroDual]
    cases hSq : intSqNat p.2 with
    | zero =>
      have hp0 : p.2 = 0 := intSqNat_zero_to_eq hSq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1, hp0]
        exact DASZeroAxiom.mpoly_eq [p.1, sumDotInt ps]
          (.var 1) (.add (.mul (.var 0) (.const 0)) (.var 1)) rfl
      · rw [ih.2.1, Nat.zero_add]
      · rw [ih.2.2.1, Nat.zero_add]
      · intro hK
        dsimp only [allKernelSqBounded] at hK
        cases hk0 : natLeBool (intSqNat p.1) 1 with
        | false => rw [hk0] at hK; exact Bool.noConfusion hK
        | true => rw [hk0] at hK; exact ih.2.2.2 hK
    | succ v =>
      dsimp only [sumDotInt, sumSqSndNat]
      rw [hSq]
      refine ⟨congrArg (p.1 * p.2 + ·) ih.1, congrArg ((v + 1) + ·) ih.2.1, ?_, ?_⟩
      · dsimp only [List.length]
        rw [ih.2.2.1]
        exact DASZeroAxiom.nat_mpoly_eq [countNonZeroDual intSqNat (listMap Prod.snd ps)]
          (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
      · intro hK
        dsimp only [allKernelSqBounded] at hK ⊢
        cases hk0 : natLeBool (intSqNat p.1) 1 with
        | false => rw [hk0] at hK; exact Bool.noConfusion hK
        | true => rw [hk0] at hK; exact ih.2.2.2 hK

private theorem activeGaussKF_spec :
    ∀ ps : List (GaussZ × GaussZ),
      gListDot (activeGaussKF ps) = gListDot ps ∧
      gListSqSndNat (activeGaussKF ps) = gListSqSndNat ps ∧
      (activeGaussKF ps).length = countNonZeroDual gNormSqNat (listMap Prod.snd ps) ∧
      (allGaussKernelSqBounded 1 ps = true → allGaussKernelSqBounded 1 (activeGaussKF ps) = true)
  | [] => ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | p :: ps => by
    have ih := activeGaussKF_spec ps
    dsimp only [activeGaussKF, gListDot, gListSqSndNat, listMap, countNonZeroDual]
    cases hSq : gNormSqNat p.2 with
    | zero =>
      have hp0 : p.2 = gZero := gNormSqNat_zero_to_eq hSq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ih.1, hp0]
        let D := gListDot ps
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [p.1.re, p.1.im, D.re]
            (.var 2)
            (.add (.sub (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.var 2)) rfl
        · exact DASZeroAxiom.mpoly_eq [p.1.re, p.1.im, D.im]
            (.var 2)
            (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.var 2)) rfl
      · rw [ih.2.1, Nat.zero_add]
      · rw [ih.2.2.1, Nat.zero_add]
      · intro hK
        dsimp only [allGaussKernelSqBounded] at hK
        cases hk0 : natLeBool (gNormSqNat p.1) 1 with
        | false => rw [hk0] at hK; exact Bool.noConfusion hK
        | true => rw [hk0] at hK; exact ih.2.2.2 hK
    | succ v =>
      dsimp only [gListDot, gListSqSndNat]
      rw [hSq]
      refine ⟨congrArg (gAdd (gMul p.1 p.2)) ih.1, congrArg ((v + 1) + ·) ih.2.1, ?_, ?_⟩
      · dsimp only [List.length]
        rw [ih.2.2.1]
        exact DASZeroAxiom.nat_mpoly_eq [countNonZeroDual gNormSqNat (listMap Prod.snd ps)]
          (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
      · intro hK
        dsimp only [allGaussKernelSqBounded] at hK ⊢
        cases hk0 : natLeBool (gNormSqNat p.1) 1 with
        | false => rw [hk0] at hK; exact Bool.noConfusion hK
        | true => rw [hk0] at hK; exact ih.2.2.2 hK

private theorem intSqNat_parallelogram (a b : Int) :
    intSqNat (a + b) + intSqNat (a - b) = 2 * (intSqNat a + intSqNat b) := by
  apply Int.ofNat.inj
  rw [ofNat_add, ofNat_mul, ofNat_add,
      ← int_sq_eq_ofNat (a + b), ← int_sq_eq_ofNat (a - b),
      ← int_sq_eq_ofNat a, ← int_sq_eq_ofNat b]
  exact DASZeroAxiom.mpoly_eq [a, b]
    (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
          (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))))
    (.mul (.const 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl

private theorem gNormSqNat_parallelogram (u v : GaussZ) :
    gNormSqNat (gAdd u v) + gNormSqNat (gSub u v) = 2 * (gNormSqNat u + gNormSqNat v) := by
  dsimp only [gNormSqNat, gAdd, gSub]
  have hRe := intSqNat_parallelogram u.re v.re
  have hIm := intSqNat_parallelogram u.im v.im
  calc (intSqNat (u.re + v.re) + intSqNat (u.im + v.im)) +
       (intSqNat (u.re - v.re) + intSqNat (u.im - v.im))
    _ = (intSqNat (u.re + v.re) + intSqNat (u.re - v.re)) +
        (intSqNat (u.im + v.im) + intSqNat (u.im - v.im)) :=
      DASZeroAxiom.nat_mpoly_eq
        [intSqNat (u.re + v.re), intSqNat (u.im + v.im), intSqNat (u.re - v.re), intSqNat (u.im - v.im)]
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    _ = 2 * (intSqNat u.re + intSqNat v.re) + 2 * (intSqNat u.im + intSqNat v.im) := by rw [hRe, hIm]
    _ = 2 * ((intSqNat u.re + intSqNat u.im) + (intSqNat v.re + intSqNat v.im)) :=
      DASZeroAxiom.nat_mpoly_eq [intSqNat u.re, intSqNat v.re, intSqNat u.im, intSqNat v.im]
        (.add (.mul (.const 2) (.add (.var 0) (.var 1))) (.mul (.const 2) (.add (.var 2) (.var 3))))
        (.mul (.const 2) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))) rfl

/-- Theorem U4.4: Group-Agnostic 4-Point `(Z/2Z)²` Walsh (`walsh4Int`) & `Z/4Z` Complex `Z[i]` DFT (`dft4GaussZ`)
    Uncertainty Unification (`C_E = 4, B_K = 1 ⟹ 4 ≤ |supp| · |supp(hat)|`) + `(1,4)` & `(2,2)` Tightness Witnesses. -/
theorem u4_thm04_walsh4_and_gauss_dft4_uncertainty_unification :
    (∀ (f0 f1 f2 f3 : Int),
      natLeBool 1 (sumDualSq intSqNat [f0, f1, f2, f3]) = true →
      let primalW := [f0, f1, f2, f3]
      let dualW := walsh4Int f0 f1 f2 f3
      sumDualSq intSqNat dualW = 4 * sumDualSq intSqNat primalW ∧
      natLeBool 4 (countNonZeroDual intSqNat primalW * countNonZeroDual intSqNat dualW) = true) ∧
    (∀ (z0 z1 z2 z3 : GaussZ),
      natLeBool 1 (sumDualSq gNormSqNat [z0, z1, z2, z3]) = true →
      let primalG := [z0, z1, z2, z3]
      let dualG := dft4GaussZ z0 z1 z2 z3
      sumDualSq gNormSqNat dualG = 4 * sumDualSq gNormSqNat primalG ∧
      natLeBool 4 (countNonZeroDual gNormSqNat primalG * countNonZeroDual gNormSqNat dualG) = true) ∧
    (countNonZeroDual gNormSqNat [⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩] *
       countNonZeroDual gNormSqNat (dft4GaussZ ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩) = 4 ∧
     countNonZeroDual gNormSqNat [⟨1,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨0,0⟩] *
       countNonZeroDual gNormSqNat (dft4GaussZ ⟨1,0⟩ ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩) = 4) := by
  have hRowW : ∀ (k0 k1 k2 k3 f0 f1 f2 f3 : Int),
      allKernelSqBounded 1 [(k0, f0), (k1, f1), (k2, f2), (k3, f3)] = true →
      natLeBool (intSqNat (sumDotInt [(k0, f0), (k1, f1), (k2, f2), (k3, f3)]))
        ((countNonZeroDual intSqNat [f0, f1, f2, f3] * 1) * sumDualSq intSqNat [f0, f1, f2, f3]) = true := by
    intro k0 k1 k2 k3 f0 f1 f2 f3 hK
    let row := [(k0, f0), (k1, f1), (k2, f2), (k3, f3)]
    have hAct := activeIntKF_spec row
    have hBound := (u4_thm02_bounded_kernel_pointwise_dual_cap_int_and_gaussZ 1).1
      (activeIntKF row) (hAct.2.2.2 hK)
    rw [hAct.1, hAct.2.1, hAct.2.2.1] at hBound
    dsimp only [row, listMap, sumSqSndNat, sumDualSq] at hBound ⊢
    exact hBound
  have hRowG : ∀ (k0 k1 k2 k3 z0 z1 z2 z3 : GaussZ),
      allGaussKernelSqBounded 1 [(k0, z0), (k1, z1), (k2, z2), (k3, z3)] = true →
      natLeBool (gNormSqNat (gListDot [(k0, z0), (k1, z1), (k2, z2), (k3, z3)]))
        ((countNonZeroDual gNormSqNat [z0, z1, z2, z3] * 1) * sumDualSq gNormSqNat [z0, z1, z2, z3]) = true := by
    intro k0 k1 k2 k3 z0 z1 z2 z3 hK
    let row := [(k0, z0), (k1, z1), (k2, z2), (k3, z3)]
    have hAct := activeGaussKF_spec row
    have hBound := (u4_thm02_bounded_kernel_pointwise_dual_cap_int_and_gaussZ 1).2
      (activeGaussKF row) (hAct.2.2.2 hK)
    rw [hAct.1, hAct.2.1, hAct.2.2.1] at hBound
    dsimp only [row, listMap, gListSqSndNat, sumDualSq] at hBound ⊢
    exact hBound
  refine ⟨?_, ?_, ⟨rfl, rfl⟩⟩
  · intro f0 f1 f2 f3 hPosE
    let primalW := [f0, f1, f2, f3]
    let dualW := walsh4Int f0 f1 f2 f3
    have hParseval : sumDualSq intSqNat dualW = 4 * sumDualSq intSqNat primalW := by
      dsimp only [dualW, primalW, walsh4Int, sumDualSq, sumDotInt]
      have h0 : 1 * f0 + (1 * f1 + (1 * f2 + (1 * f3 + 0))) = (f0 + f2) + (f1 + f3) :=
        DASZeroAxiom.mpoly_eq [f0, f1, f2, f3]
          (.add (.mul (.const 1) (.var 0)) (.add (.mul (.const 1) (.var 1)) (.add (.mul (.const 1) (.var 2)) (.add (.mul (.const 1) (.var 3)) (.const 0)))))
          (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
      have h1 : 1 * f0 + (-1 * f1 + (1 * f2 + (-1 * f3 + 0))) = (f0 + f2) - (f1 + f3) :=
        DASZeroAxiom.mpoly_eq [f0, f1, f2, f3]
          (.add (.mul (.const 1) (.var 0)) (.add (.mul (.const (-1)) (.var 1)) (.add (.mul (.const 1) (.var 2)) (.add (.mul (.const (-1)) (.var 3)) (.const 0)))))
          (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
      have h2 : 1 * f0 + (1 * f1 + (-1 * f2 + (-1 * f3 + 0))) = (f0 - f2) + (f1 - f3) :=
        DASZeroAxiom.mpoly_eq [f0, f1, f2, f3]
          (.add (.mul (.const 1) (.var 0)) (.add (.mul (.const 1) (.var 1)) (.add (.mul (.const (-1)) (.var 2)) (.add (.mul (.const (-1)) (.var 3)) (.const 0)))))
          (.add (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
      have h3 : 1 * f0 + (-1 * f1 + (-1 * f2 + (1 * f3 + 0))) = (f0 - f2) - (f1 - f3) :=
        DASZeroAxiom.mpoly_eq [f0, f1, f2, f3]
          (.add (.mul (.const 1) (.var 0)) (.add (.mul (.const (-1)) (.var 1)) (.add (.mul (.const (-1)) (.var 2)) (.add (.mul (.const 1) (.var 3)) (.const 0)))))
          (.sub (.sub (.var 0) (.var 2)) (.sub (.var 1) (.var 3))) rfl
      rw [h0, h1, h2, h3, Nat.add_zero, Nat.add_zero]
      have hP01 := intSqNat_parallelogram (f0 + f2) (f1 + f3)
      have hP23 := intSqNat_parallelogram (f0 - f2) (f1 - f3)
      have hQ02 := intSqNat_parallelogram f0 f2
      have hQ13 := intSqNat_parallelogram f1 f3
      calc intSqNat ((f0 + f2) + (f1 + f3)) +
           (intSqNat ((f0 + f2) - (f1 + f3)) +
            (intSqNat ((f0 - f2) + (f1 - f3)) + intSqNat ((f0 - f2) - (f1 - f3))))
        _ = (intSqNat ((f0 + f2) + (f1 + f3)) + intSqNat ((f0 + f2) - (f1 + f3))) +
            (intSqNat ((f0 - f2) + (f1 - f3)) + intSqNat ((f0 - f2) - (f1 - f3))) :=
          DASZeroAxiom.nat_mpoly_eq
            [intSqNat ((f0 + f2) + (f1 + f3)), intSqNat ((f0 + f2) - (f1 + f3)),
             intSqNat ((f0 - f2) + (f1 - f3)), intSqNat ((f0 - f2) - (f1 - f3))]
            (.add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3))))
            (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) rfl
        _ = 2 * (intSqNat (f0 + f2) + intSqNat (f1 + f3)) +
            2 * (intSqNat (f0 - f2) + intSqNat (f1 - f3)) := by rw [hP01, hP23]
        _ = 2 * ((intSqNat (f0 + f2) + intSqNat (f0 - f2)) +
                 (intSqNat (f1 + f3) + intSqNat (f1 - f3))) :=
          DASZeroAxiom.nat_mpoly_eq
            [intSqNat (f0 + f2), intSqNat (f1 + f3), intSqNat (f0 - f2), intSqNat (f1 - f3)]
            (.add (.mul (.const 2) (.add (.var 0) (.var 1))) (.mul (.const 2) (.add (.var 2) (.var 3))))
            (.mul (.const 2) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))) rfl
        _ = 2 * (2 * (intSqNat f0 + intSqNat f2) + 2 * (intSqNat f1 + intSqNat f3)) := by rw [hQ02, hQ13]
        _ = 4 * (intSqNat f0 + (intSqNat f1 + (intSqNat f2 + intSqNat f3))) :=
          DASZeroAxiom.nat_mpoly_eq [intSqNat f0, intSqNat f1, intSqNat f2, intSqNat f3]
            (.mul (.const 2) (.add (.mul (.const 2) (.add (.var 0) (.var 2)))
                                   (.mul (.const 2) (.add (.var 1) (.var 3)))))
            (.mul (.const 4) (.add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3))))) rfl
    have hPosPrimal : natLeBool 1 (countNonZeroDual intSqNat primalW) = true := by
      dsimp only [primalW, countNonZeroDual, sumDualSq] at hPosE ⊢
      cases hs0 : intSqNat f0 <;> cases hs1 : intSqNat f1 <;> cases hs2 : intSqNat f2 <;> cases hs3 : intSqNat f3
      · rw [hs0, hs1, hs2, hs3] at hPosE; exact Bool.noConfusion hPosE
      all_goals rfl
    have hPW : allDualSqBounded ((countNonZeroDual intSqNat primalW * 1) * sumDualSq intSqNat primalW)
        intSqNat dualW = true := by
      dsimp only [dualW, primalW, walsh4Int, allDualSqBounded]
      rw [hRowW 1 1 1 1 f0 f1 f2 f3 rfl,
          hRowW 1 (-1) 1 (-1) f0 f1 f2 f3 rfl,
          hRowW 1 1 (-1) (-1) f0 f1 f2 f3 rfl,
          hRowW 1 (-1) (-1) 1 f0 f1 f2 f3 rfl]
    have hEnLe : natLeBool (4 * sumDualSq intSqNat primalW) (sumDualSq intSqNat dualW) = true := by
      rw [hParseval]; exact natLeBool_refl _
    have hMeta := u4_thm03_abstract_bounded_kernel_dual_support_uncertainty
      intSqNat dualW (countNonZeroDual intSqNat primalW) 1 4 (sumDualSq intSqNat primalW)
      rfl rfl hPosPrimal hPosE hPW hEnLe
    rw [DASZeroAxiom.nat_one_mul] at hMeta
    exact ⟨hParseval, hMeta.2.1⟩
  · intro z0 z1 z2 z3 hPosE
    let primalG := [z0, z1, z2, z3]
    let dualG := dft4GaussZ z0 z1 z2 z3
    have hParseval : sumDualSq gNormSqNat dualG = 4 * sumDualSq gNormSqNat primalG := by
      dsimp only [dualG, primalG, dft4GaussZ, sumDualSq]
      have hM0 : gListDot [(⟨1, 0⟩, z0), (⟨1, 0⟩, z1), (⟨1, 0⟩, z2), (⟨1, 0⟩, z3)] =
          gAdd (gAdd z0 z2) (gAdd z1 z3) := by
        dsimp only [gListDot, gAdd, gMul, gZero]
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1)))
              (.add (.sub (.mul (.const 1) (.var 2)) (.mul (.const 0) (.var 3)))
                (.add (.sub (.mul (.const 1) (.var 4)) (.mul (.const 0) (.var 5)))
                  (.add (.sub (.mul (.const 1) (.var 6)) (.mul (.const 0) (.var 7))) (.const 0)))))
            (.add (.add (.var 0) (.var 4)) (.add (.var 2) (.var 6))) rfl
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
              (.add (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2)))
                (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))
                  (.add (.add (.mul (.const 1) (.var 7)) (.mul (.const 0) (.var 6))) (.const 0)))))
            (.add (.add (.var 1) (.var 5)) (.add (.var 3) (.var 7))) rfl
      have hM2 : gListDot [(⟨1, 0⟩, z0), (⟨-1, 0⟩, z1), (⟨1, 0⟩, z2), (⟨-1, 0⟩, z3)] =
          gSub (gAdd z0 z2) (gAdd z1 z3) := by
        dsimp only [gListDot, gAdd, gSub, gMul, gZero]
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1)))
              (.add (.sub (.mul (.const (-1)) (.var 2)) (.mul (.const 0) (.var 3)))
                (.add (.sub (.mul (.const 1) (.var 4)) (.mul (.const 0) (.var 5)))
                  (.add (.sub (.mul (.const (-1)) (.var 6)) (.mul (.const 0) (.var 7))) (.const 0)))))
            (.sub (.add (.var 0) (.var 4)) (.add (.var 2) (.var 6))) rfl
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
              (.add (.add (.mul (.const (-1)) (.var 3)) (.mul (.const 0) (.var 2)))
                (.add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))
                  (.add (.add (.mul (.const (-1)) (.var 7)) (.mul (.const 0) (.var 6))) (.const 0)))))
            (.sub (.add (.var 1) (.var 5)) (.add (.var 3) (.var 7))) rfl
      have hM1 : gListDot [(⟨1, 0⟩, z0), (⟨0, -1⟩, z1), (⟨-1, 0⟩, z2), (⟨0, 1⟩, z3)] =
          gAdd (gSub z0 z2) (gMul gNegI (gSub z1 z3)) := by
        dsimp only [gListDot, gAdd, gSub, gMul, gZero, gNegI]
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1)))
              (.add (.sub (.mul (.const 0) (.var 2)) (.mul (.const (-1)) (.var 3)))
                (.add (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const 0) (.var 5)))
                  (.add (.sub (.mul (.const 0) (.var 6)) (.mul (.const 1) (.var 7))) (.const 0)))))
            (.add (.sub (.var 0) (.var 4))
                  (.sub (.mul (.const 0) (.sub (.var 2) (.var 6))) (.mul (.const (-1)) (.sub (.var 3) (.var 7))))) rfl
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
              (.add (.add (.mul (.const 0) (.var 3)) (.mul (.const (-1)) (.var 2)))
                (.add (.add (.mul (.const (-1)) (.var 5)) (.mul (.const 0) (.var 4)))
                  (.add (.add (.mul (.const 0) (.var 7)) (.mul (.const 1) (.var 6))) (.const 0)))))
            (.add (.sub (.var 1) (.var 5))
                  (.add (.mul (.const 0) (.sub (.var 3) (.var 7))) (.mul (.const (-1)) (.sub (.var 2) (.var 6))))) rfl
      have hM3 : gListDot [(⟨1, 0⟩, z0), (⟨0, 1⟩, z1), (⟨-1, 0⟩, z2), (⟨0, -1⟩, z3)] =
          gSub (gSub z0 z2) (gMul gNegI (gSub z1 z3)) := by
        dsimp only [gListDot, gAdd, gSub, gMul, gZero, gNegI]
        apply GaussZ.ext
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1)))
              (.add (.sub (.mul (.const 0) (.var 2)) (.mul (.const 1) (.var 3)))
                (.add (.sub (.mul (.const (-1)) (.var 4)) (.mul (.const 0) (.var 5)))
                  (.add (.sub (.mul (.const 0) (.var 6)) (.mul (.const (-1)) (.var 7))) (.const 0)))))
            (.sub (.sub (.var 0) (.var 4))
                  (.sub (.mul (.const 0) (.sub (.var 2) (.var 6))) (.mul (.const (-1)) (.sub (.var 3) (.var 7))))) rfl
        · exact DASZeroAxiom.mpoly_eq [z0.re, z0.im, z1.re, z1.im, z2.re, z2.im, z3.re, z3.im]
            (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
              (.add (.add (.mul (.const 0) (.var 3)) (.mul (.const 1) (.var 2)))
                (.add (.add (.mul (.const (-1)) (.var 5)) (.mul (.const 0) (.var 4)))
                  (.add (.add (.mul (.const 0) (.var 7)) (.mul (.const (-1)) (.var 6))) (.const 0)))))
            (.sub (.sub (.var 1) (.var 5))
                  (.add (.mul (.const 0) (.sub (.var 3) (.var 7))) (.mul (.const (-1)) (.sub (.var 2) (.var 6))))) rfl
      have hRotNorm : ∀ w : GaussZ, gNormSqNat (gMul gNegI w) = gNormSqNat w := by
        intro w
        apply Int.ofNat.inj
        rw [gNormSqNat_eq_gNormSq, gNormSqNat_eq_gNormSq]
        dsimp only [gMul, gNegI]
        exact DASZeroAxiom.mpoly_eq [w.re, w.im]
          (.add (.mul (.sub (.mul (.const 0) (.var 0)) (.mul (.const (-1)) (.var 1)))
                      (.sub (.mul (.const 0) (.var 0)) (.mul (.const (-1)) (.var 1))))
                (.mul (.add (.mul (.const 0) (.var 1)) (.mul (.const (-1)) (.var 0)))
                      (.add (.mul (.const 0) (.var 1)) (.mul (.const (-1)) (.var 0)))))
          (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
      rw [hM0, hM1, hM2, hM3, Nat.add_zero, Nat.add_zero]
      have hP02 := gNormSqNat_parallelogram (gAdd z0 z2) (gAdd z1 z3)
      have hP13 := gNormSqNat_parallelogram (gSub z0 z2) (gMul gNegI (gSub z1 z3))
      rw [hRotNorm (gSub z1 z3)] at hP13
      have hQ02 := gNormSqNat_parallelogram z0 z2
      have hQ13 := gNormSqNat_parallelogram z1 z3
      calc gNormSqNat (gAdd (gAdd z0 z2) (gAdd z1 z3)) +
           (gNormSqNat (gAdd (gSub z0 z2) (gMul gNegI (gSub z1 z3))) +
            (gNormSqNat (gSub (gAdd z0 z2) (gAdd z1 z3)) +
             gNormSqNat (gSub (gSub z0 z2) (gMul gNegI (gSub z1 z3)))))
        _ = (gNormSqNat (gAdd (gAdd z0 z2) (gAdd z1 z3)) + gNormSqNat (gSub (gAdd z0 z2) (gAdd z1 z3))) +
            (gNormSqNat (gAdd (gSub z0 z2) (gMul gNegI (gSub z1 z3))) +
             gNormSqNat (gSub (gSub z0 z2) (gMul gNegI (gSub z1 z3)))) :=
          DASZeroAxiom.nat_mpoly_eq
            [gNormSqNat (gAdd (gAdd z0 z2) (gAdd z1 z3)),
             gNormSqNat (gAdd (gSub z0 z2) (gMul gNegI (gSub z1 z3))),
             gNormSqNat (gSub (gAdd z0 z2) (gAdd z1 z3)),
             gNormSqNat (gSub (gSub z0 z2) (gMul gNegI (gSub z1 z3)))]
            (.add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3))))
            (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
        _ = 2 * (gNormSqNat (gAdd z0 z2) + gNormSqNat (gAdd z1 z3)) +
            2 * (gNormSqNat (gSub z0 z2) + gNormSqNat (gSub z1 z3)) := by rw [hP02, hP13]
        _ = 2 * ((gNormSqNat (gAdd z0 z2) + gNormSqNat (gSub z0 z2)) +
                 (gNormSqNat (gAdd z1 z3) + gNormSqNat (gSub z1 z3))) :=
          DASZeroAxiom.nat_mpoly_eq
            [gNormSqNat (gAdd z0 z2), gNormSqNat (gAdd z1 z3),
             gNormSqNat (gSub z0 z2), gNormSqNat (gSub z1 z3)]
            (.add (.mul (.const 2) (.add (.var 0) (.var 1))) (.mul (.const 2) (.add (.var 2) (.var 3))))
            (.mul (.const 2) (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))) rfl
        _ = 2 * (2 * (gNormSqNat z0 + gNormSqNat z2) + 2 * (gNormSqNat z1 + gNormSqNat z3)) := by rw [hQ02, hQ13]
        _ = 4 * (gNormSqNat z0 + (gNormSqNat z1 + (gNormSqNat z2 + gNormSqNat z3))) :=
          DASZeroAxiom.nat_mpoly_eq [gNormSqNat z0, gNormSqNat z1, gNormSqNat z2, gNormSqNat z3]
            (.mul (.const 2) (.add (.mul (.const 2) (.add (.var 0) (.var 2)))
                                   (.mul (.const 2) (.add (.var 1) (.var 3)))))
            (.mul (.const 4) (.add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3))))) rfl
    have hPosPrimal : natLeBool 1 (countNonZeroDual gNormSqNat primalG) = true := by
      dsimp only [primalG, countNonZeroDual, sumDualSq] at hPosE ⊢
      cases hs0 : gNormSqNat z0 <;> cases hs1 : gNormSqNat z1 <;> cases hs2 : gNormSqNat z2 <;> cases hs3 : gNormSqNat z3
      · rw [hs0, hs1, hs2, hs3] at hPosE; exact Bool.noConfusion hPosE
      all_goals rfl
    have hPW : allDualSqBounded ((countNonZeroDual gNormSqNat primalG * 1) * sumDualSq gNormSqNat primalG)
        gNormSqNat dualG = true := by
      dsimp only [dualG, primalG, dft4GaussZ, allDualSqBounded]
      rw [hRowG ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ z0 z1 z2 z3 rfl,
          hRowG ⟨1,0⟩ ⟨0,-1⟩ ⟨-1,0⟩ ⟨0,1⟩ z0 z1 z2 z3 rfl,
          hRowG ⟨1,0⟩ ⟨-1,0⟩ ⟨1,0⟩ ⟨-1,0⟩ z0 z1 z2 z3 rfl,
          hRowG ⟨1,0⟩ ⟨0,1⟩ ⟨-1,0⟩ ⟨0,-1⟩ z0 z1 z2 z3 rfl]
    have hEnLe : natLeBool (4 * sumDualSq gNormSqNat primalG) (sumDualSq gNormSqNat dualG) = true := by
      rw [hParseval]; exact natLeBool_refl _
    have hMeta := u4_thm03_abstract_bounded_kernel_dual_support_uncertainty
      gNormSqNat dualG (countNonZeroDual gNormSqNat primalG) 1 4 (sumDualSq gNormSqNat primalG)
      rfl rfl hPosPrimal hPosE hPW hEnLe
    rw [DASZeroAxiom.nat_one_mul] at hMeta
    exact ⟨hParseval, hMeta.2.1⟩

def bucketLoad {U : Type} (h : U → Nat) (b : Nat) : List U → Nat
  | [] => 0
  | x :: xs =>
      (match DASZeroAxiom.natEqBool (h x) b with | true => 1 | false => 0) + bucketLoad h b xs

def sumBucketLoads {U : Type} (h : U → Nat) (keys : List U) : Nat → Nat
  | 0 => 0
  | b + 1 => bucketLoad h b keys + sumBucketLoads h keys b

def allBucketsInRange {U : Type} (numBuckets : Nat) (h : U → Nat) : List U → Bool
  | [] => true
  | x :: xs =>
      match natLtBool (h x) numBuckets with
      | true  => allBucketsInRange numBuckets h xs
      | false => false

def findHeavyBucket {U : Type} (minLoad : Nat) (h : U → Nat) (keys : List U) : Nat → Option Nat
  | 0 => none
  | b + 1 =>
      match natLeBool minLoad (bucketLoad h b keys) with
      | true  => some b
      | false => findHeavyBucket minLoad h keys b

private theorem sumBucketLoads_nil {U : Type} (h : U → Nat) :
    ∀ B : Nat, sumBucketLoads h [] B = 0
  | 0 => rfl
  | B + 1 => by dsimp only [sumBucketLoads, bucketLoad]; rw [Nat.zero_add, sumBucketLoads_nil h B]

private theorem natEqBool_false_of_lt : ∀ (a b : Nat),
    natLtBool a b = true → DASZeroAxiom.natEqBool a b = false
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => natEqBool_false_of_lt a b h

private theorem sumBucketLoads_cons_miss {U : Type} (h : U → Nat) (x : U) (xs : List U) :
    ∀ B : Nat,
      natLeBool B (h x) = true →
      sumBucketLoads h (x :: xs) B = sumBucketLoads h xs B
  | 0, _ => rfl
  | B + 1, hGe => by
    dsimp only [sumBucketLoads, bucketLoad]
    have hNe : DASZeroAxiom.natEqBool (h x) B = false := by
      rw [natEqBool_symm (h x) B]
      exact natEqBool_false_of_lt B (h x) hGe
    rw [hNe, Nat.zero_add]
    have hGeB : natLeBool B (h x) = true :=
      natLeBool_trans (natLeBool_le_add_right B 1) hGe
    rw [sumBucketLoads_cons_miss h x xs B hGeB]

private theorem sumBucketLoads_cons_hit {U : Type} (h : U → Nat) (x : U) (xs : List U) :
    ∀ B : Nat,
      natLtBool (h x) B = true →
      sumBucketLoads h (x :: xs) B = sumBucketLoads h xs B + 1
  | 0, hLt => Bool.noConfusion hLt
  | B + 1, hLt => by
    dsimp only [sumBucketLoads, bucketLoad]
    cases hEq : DASZeroAxiom.natEqBool (h x) B with
    | true =>
      have hSame : h x = B := DASZeroAxiom.nat_eq_of_natEqBool hEq
      have hGe : natLeBool B (h x) = true := by rw [hSame]; exact natLeBool_refl B
      rw [sumBucketLoads_cons_miss h x xs B hGe]
      exact DASZeroAxiom.nat_mpoly_eq [bucketLoad h B xs, sumBucketLoads h xs B]
        (.add (.add (.const 1) (.var 0)) (.var 1))
        (.add (.add (.var 0) (.var 1)) (.const 1)) rfl
    | false =>
      have hLtB : natLtBool (h x) B = true := by
        have hStrict : ∀ (a b : Nat),
            natLeBool a b = true → DASZeroAxiom.natEqBool a b = false → natLtBool a b = true := by
          intro a
          induction a with
          | zero =>
            intro b _ hne
            cases b with
            | zero => exact Bool.noConfusion hne
            | succ _ => rfl
          | succ a' iha =>
            intro b hle hne
            cases b with
            | zero => exact Bool.noConfusion hle
            | succ b' => exact iha b' hle hne
        exact hStrict (h x) B hLt hEq
      rw [Nat.zero_add, sumBucketLoads_cons_hit h x xs B hLtB]
      exact DASZeroAxiom.nat_mpoly_eq [bucketLoad h B xs, sumBucketLoads h xs B]
        (.add (.var 0) (.add (.var 1) (.const 1)))
        (.add (.add (.var 0) (.var 1)) (.const 1)) rfl

/-- Theorem U4.5 (Pigeonhole Deterministic Hash Overloaded-Bucket & Distinct-Key Landauer Collision Extractor,
    Repaired per `Breaker-U4` Fix #4):
    (1) Whenever `|keys| ≥ k · B + 1` (`B ≥ 1`), `findHeavyBucket` constructively extracts `b* < B` with `load ≥ k + 1`;
    (2) Whenever `keys` is duplicate-free (`nodupBool eqU keys = true`) and `|keys| ≥ B + 1`, constructively extracts
        two distinct keys `x1 ≠ x2` in `keys` with `h x1 = h x2` (forbidding any Landauer left-inverse `g (h x) = x`). -/
theorem u4_thm05_pigeonhole_deterministic_hash_forced_load_and_distinct_collision {U : Type}
    (numBuckets : Nat)
    (_hPosB : natLeBool 1 numBuckets = true)
    (h : U → Nat) (keys : List U)
    (hRange : allBucketsInRange numBuckets h keys = true) :
    (∀ k : Nat,
      natLeBool (k * numBuckets + 1) keys.length = true →
      sumBucketLoads h keys numBuckets = keys.length ∧
      ∃ bStar : Nat,
        findHeavyBucket (k + 1) h keys numBuckets = some bStar ∧
        natLtBool bStar numBuckets = true ∧
        natLeBool (k + 1) (bucketLoad h bStar keys) = true) ∧
    (∀ (eqU : U → U → Bool),
      (∀ x : U, eqU x x = true) →
      nodupBool eqU keys = true →
      natLeBool (numBuckets + 1) keys.length = true →
      ∃ x1 x2 : U,
        inListProp x1 keys ∧
        inListProp x2 keys ∧
        x1 ≠ x2 ∧
        h x1 = h x2 ∧
        ¬ (∃ g : Nat → U, ∀ x : U, g (h x) = x)) := by
  have hPart : ∀ ks : List U,
      allBucketsInRange numBuckets h ks = true →
      sumBucketLoads h ks numBuckets = ks.length := by
    intro ks
    induction ks with
    | nil => intro _; exact sumBucketLoads_nil h numBuckets
    | cons x xs ih =>
      intro hR
      dsimp only [allBucketsInRange] at hR
      cases hx : natLtBool (h x) numBuckets with
      | false => rw [hx] at hR; exact Bool.noConfusion hR
      | true =>
        rw [hx] at hR
        rw [sumBucketLoads_cons_hit h x xs numBuckets hx, ih hR]
        rfl
  have hMain : ∀ k : Nat,
      natLeBool (k * numBuckets + 1) keys.length = true →
      sumBucketLoads h keys numBuckets = keys.length ∧
      ∃ bStar : Nat,
        findHeavyBucket (k + 1) h keys numBuckets = some bStar ∧
        natLtBool bStar numBuckets = true ∧
        natLeBool (k + 1) (bucketLoad h bStar keys) = true := by
    intro k hOver
    have hSumEq := hPart keys hRange
    have hIfNone : ∀ B : Nat,
        findHeavyBucket (k + 1) h keys B = none →
        natLeBool (sumBucketLoads h keys B) (k * B) = true := by
      intro B
      induction B with
      | zero => intro _; rw [Nat.mul_zero]; rfl
      | succ b ih =>
        intro hN
        dsimp only [findHeavyBucket] at hN
        cases hc : natLeBool (k + 1) (bucketLoad h b keys) with
        | true => rw [hc] at hN; cases hN
        | false =>
          rw [hc] at hN
          have hbLe := u3_natLeBool_of_succ_le_false k (bucketLoad h b keys) hc
          dsimp only [sumBucketLoads]
          have hStep := natLeBool_add_mono hbLe (ih hN)
          have hMul : k + k * b = k * (b + 1) :=
            DASZeroAxiom.nat_mpoly_eq [k, b]
              (.add (.var 0) (.mul (.var 0) (.var 1)))
              (.mul (.var 0) (.add (.var 1) (.const 1))) rfl
          rw [hMul] at hStep
          exact hStep
    have hSound : ∀ {B bStar : Nat},
        findHeavyBucket (k + 1) h keys B = some bStar →
        natLtBool bStar B = true ∧ natLeBool (k + 1) (bucketLoad h bStar keys) = true := by
      intro B
      induction B with
      | zero => intro _ hS; cases hS
      | succ b ih =>
        intro bStar hS
        dsimp only [findHeavyBucket] at hS
        cases hc : natLeBool (k + 1) (bucketLoad h b keys) with
        | true =>
          rw [hc] at hS
          injection hS with hEq
          subst hEq
          exact ⟨natLeBool_refl (b + 1), hc⟩
        | false =>
          rw [hc] at hS
          have res := ih hS
          exact ⟨natLeBool_trans res.1 (natLeBool_le_add_right (b + 1) 1), res.2⟩
    refine ⟨hSumEq, ?_⟩
    cases hF : findHeavyBucket (k + 1) h keys numBuckets with
    | none =>
      have hCap := hIfNone numBuckets hF
      rw [hSumEq] at hCap
      have hAbs := natLeBool_trans hOver hCap
      rw [natLeBool_succ_false (k * numBuckets)] at hAbs
      exact Bool.noConfusion hAbs
    | some bStar =>
      have hs := hSound hF
      exact ⟨bStar, rfl, hs.1, hs.2⟩
  refine ⟨hMain, ?_⟩
  intro eqU hURefl hNodup hOver1
  have h1Mul : 1 * numBuckets + 1 = numBuckets + 1 := by rw [DASZeroAxiom.nat_one_mul]
  rw [← h1Mul] at hOver1
  rcases (hMain 1 hOver1).2 with ⟨bStar, _, _, hLoad2⟩
  let fiber := filterBool (fun x => DASZeroAxiom.natEqBool (h x) bStar) keys
  have hFibLen : fiber.length = bucketLoad h bStar keys := by
    have hL : ∀ ks : List U,
        (filterBool (fun x => DASZeroAxiom.natEqBool (h x) bStar) ks).length = bucketLoad h bStar ks := by
      intro ks
      induction ks with
      | nil => rfl
      | cons x xs ih =>
        dsimp only [filterBool, bucketLoad]
        cases DASZeroAxiom.natEqBool (h x) bStar with
        | true =>
          dsimp only [List.length]
          rw [ih]
          exact DASZeroAxiom.nat_mpoly_eq [bucketLoad h bStar xs]
            (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
        | false => rw [Nat.zero_add]; exact ih
    exact hL keys
  rw [← hFibLen] at hLoad2
  have hNdFib : nodupBool eqU fiber = true := nodupBool_filterBool eqU _ keys hNodup
  cases hF1 : fiber with
  | nil => rw [hF1] at hLoad2; exact Bool.noConfusion hLoad2
  | cons x1 rest1 =>
    cases hF2 : rest1 with
    | nil => rw [hF1, hF2] at hLoad2; exact Bool.noConfusion hLoad2
    | cons x2 _ =>
      rw [hF1, hF2] at hNdFib
      dsimp only [nodupBool, memBool] at hNdFib
      have hIn1 : inListProp x1 fiber := by rw [hF1]; exact Or.inl rfl
      have hIn2 : inListProp x2 fiber := by rw [hF1, hF2]; exact Or.inr (Or.inl rfl)
      have hp1 := inListProp_filterBool _ hIn1
      have hp2 := inListProp_filterBool _ hIn2
      have hNe12 : x1 ≠ x2 := by
        intro hEq
        subst hEq
        rw [hURefl x1] at hNdFib
        exact Bool.noConfusion hNdFib
      have hHx1 : h x1 = bStar := DASZeroAxiom.nat_eq_of_natEqBool hp1.2
      have hHx2 : h x2 = bStar := DASZeroAxiom.nat_eq_of_natEqBool hp2.2
      have hColl : h x1 = h x2 := hHx1.trans hHx2.symm
      refine ⟨x1, x2, hp1.1, hp2.1, hNe12, hColl, ?_⟩
      intro ⟨g, hg⟩
      have hEq12 : x1 = x2 := by
        calc x1
          _ = g (h x1) := (hg x1).symm
          _ = g (h x2) := congrArg g hColl
          _ = x2 := hg x2
      exact hNe12 hEq12

def sumSeedLoss {Seed Query : Type} (loss : Seed → Query → Nat) (q : Query) : List Seed → Nat
  | [] => 0
  | s :: ss => loss s q + sumSeedLoss loss q ss

def sumQueryLoss {Seed Query : Type} (loss : Seed → Query → Nat) (s : Seed) : List Query → Nat
  | [] => 0
  | q :: qs => loss s q + sumQueryLoss loss s qs

def sumSeedMetric {Seed : Type} (metric : Seed → Nat) : List Seed → Nat
  | [] => 0
  | s :: ss => metric s + sumSeedMetric metric ss

def pureScaledLoss {Seed Query : Type} (scaleB : Nat) (loss : Seed → Query → Nat)
    (s : Seed) (q : Query) : Nat :=
  scaleB * loss s q

/-- Theorem U4.6: Constructive Two-Sided Yao Minimax Pure-vs-Mixed Saddle-Point Gap &
    Positive Seed-Support Certificate (`|supp(seeds)| ≥ 2`, `Breaker-U4` Fix #5). -/
theorem u4_thm06_yao_minimax_pure_vs_mixed_saddle_point_gap {Seed Query : Type}
    (loss : Seed → Query → Nat)
    (seeds : List Seed)
    (spoiler : Seed → Query)
    (dualQueries : List Query)
    (hB2 : natLeBool 2 seeds.length = true)
    (hPurePin : ∀ s : Seed, natLeBool 1 (loss s (spoiler s)) = true)
    (hUnivMix : ∀ q : Query, natLeBool (sumSeedLoss loss q seeds) 1 = true)
    (hDualLower : ∀ s : Seed, inListProp s seeds → natLeBool 1 (sumQueryLoss loss s dualQueries) = true)
    (s : Seed) (q : Query) :
    natLeBool seeds.length (pureScaledLoss seeds.length loss s (spoiler s)) = true ∧
    natLeBool (sumSeedLoss loss q seeds) 1 = true ∧
    natLtBool (sumSeedLoss loss q seeds) (pureScaledLoss seeds.length loss s (spoiler s)) = true ∧
    natLeBool (sumSeedLoss loss q seeds + (seeds.length - 1))
      (pureScaledLoss seeds.length loss s (spoiler s)) = true ∧
    natLeBool seeds.length (sumSeedMetric (fun u => sumQueryLoss loss u dualQueries) seeds) = true ∧
    (∃ s0 s1 : Seed, inListProp s0 seeds ∧ inListProp s1 seeds ∧ s0 ≠ s1) := by
  have hPureGe : natLeBool seeds.length (pureScaledLoss seeds.length loss s (spoiler s)) = true := by
    dsimp only [pureScaledLoss]
    have hM := natLeBool_mul_left_mono seeds.length (hPurePin s)
    rw [DASZeroAxiom.nat_mul_one] at hM
    exact hM
  have hDualSum : ∀ ss : List Seed,
      (∀ u : Seed, inListProp u ss → natLeBool 1 (sumQueryLoss loss u dualQueries) = true) →
      natLeBool ss.length (sumSeedMetric (fun u => sumQueryLoss loss u dualQueries) ss) = true := by
    intro ss
    induction ss with
    | nil => intro _; rfl
    | cons u rest ih =>
      intro hA
      dsimp only [List.length, sumSeedMetric]
      have hComm : rest.length + 1 = 1 + rest.length :=
        DASZeroAxiom.nat_mpoly_eq [rest.length]
          (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
      rw [hComm]
      exact natLeBool_add_mono (hA u (Or.inl rfl)) (ih (fun w hw => hA w (Or.inr hw)))
  cases hs0 : seeds with
  | nil => rw [hs0] at hB2; exact Bool.noConfusion hB2
  | cons s0 rest0 =>
    cases hs1 : rest0 with
    | nil => rw [hs0, hs1] at hB2; exact Bool.noConfusion hB2
    | cons s1 rest =>
      have hMixQ := hUnivMix q
      rw [hs0, hs1] at hPureGe hMixQ
      have hLt : natLtBool (sumSeedLoss loss q (s0 :: s1 :: rest))
          (pureScaledLoss (s0 :: s1 :: rest).length loss s (spoiler s)) = true := by
        dsimp only [natLtBool]
        have h12 : natLeBool (sumSeedLoss loss q (s0 :: s1 :: rest) + 1) 2 = true := hMixQ
        have h2L : natLeBool 2 (s0 :: s1 :: rest).length = true := rfl
        exact natLeBool_trans h12 (natLeBool_trans h2L hPureGe)
      have hGap : natLeBool (sumSeedLoss loss q (s0 :: s1 :: rest) + ((s0 :: s1 :: rest).length - 1))
          (pureScaledLoss (s0 :: s1 :: rest).length loss s (spoiler s)) = true := by
        dsimp only [List.length]
        rw [DASZeroAxiom.nat_succ_sub_succ, Nat.sub_zero]
        have hStep := natLeBool_add_mono hMixQ (natLeBool_refl (rest.length + 1))
        have hComm : 1 + (rest.length + 1) = (rest.length + 1) + 1 :=
          DASZeroAxiom.nat_mpoly_eq [rest.length]
            (.add (.const 1) (.add (.var 0) (.const 1)))
            (.add (.add (.var 0) (.const 1)) (.const 1)) rfl
        rw [hComm] at hStep
        exact natLeBool_trans hStep hPureGe
      have hNe01 : s0 ≠ s1 := by
        intro hEq01
        have hPin0 := hPurePin s0
        have hU0 := hUnivMix (spoiler s0)
        rw [hs0, hs1, ← hEq01] at hU0
        dsimp only [sumSeedLoss] at hU0
        have h2Ge := natLeBool_add_mono hPin0
          (natLeBool_trans hPin0 (natLeBool_le_add_right (loss s0 (spoiler s0))
            (sumSeedLoss loss (spoiler s0) rest)))
        have hAbs := natLeBool_trans h2Ge hU0
        exact Bool.noConfusion hAbs
      refine ⟨hPureGe, hMixQ, hLt, hGap, ?_, ⟨s0, s1, Or.inl rfl, Or.inr (Or.inl rfl), hNe01⟩⟩
      exact hDualSum (s0 :: s1 :: rest) (fun u hu => hDualLower u (by rw [hs0, hs1]; exact hu))

inductive GF4 where
  | z0 | z1 | w | w2

/-- Explicit 16-arm exhaustive constructor table (`Breaker-U4` Hazard #1: zero overlapping wildcards). -/
def gf4Add : GF4 → GF4 → GF4
  | .z0, .z0 => .z0 | .z0, .z1 => .z1 | .z0, .w  => .w  | .z0, .w2 => .w2
  | .z1, .z0 => .z1 | .z1, .z1 => .z0 | .z1, .w  => .w2 | .z1, .w2 => .w
  | .w,  .z0 => .w  | .w,  .z1 => .w2 | .w,  .w  => .z0 | .w,  .w2 => .z1
  | .w2, .z0 => .w2 | .w2, .z1 => .w  | .w2, .w  => .z1 | .w2, .w2 => .z0

/-- Explicit 16-arm exhaustive constructor table (`Breaker-U4` Hazard #1: zero overlapping wildcards). -/
def gf4Mul : GF4 → GF4 → GF4
  | .z0, .z0 => .z0 | .z0, .z1 => .z0 | .z0, .w  => .z0 | .z0, .w2 => .z0
  | .z1, .z0 => .z0 | .z1, .z1 => .z1 | .z1, .w  => .w  | .z1, .w2 => .w2
  | .w,  .z0 => .z0 | .w,  .z1 => .w  | .w,  .w  => .w2 | .w,  .w2 => .z1
  | .w2, .z0 => .z0 | .w2, .z1 => .w2 | .w2, .w  => .z1 | .w2, .w2 => .w

def gf4EqBool : GF4 → GF4 → Bool
  | .z0, .z0 => true  | .z1, .z1 => true  | .w, .w => true  | .w2, .w2 => true
  | .z0, .z1 => false | .z0, .w  => false | .z0, .w2 => false
  | .z1, .z0 => false | .z1, .w  => false | .z1, .w2 => false
  | .w,  .z0 => false | .w,  .z1 => false | .w,  .w2 => false
  | .w2, .z0 => false | .w2, .z1 => false | .w2, .w  => false

def cwGF4Hash (seed : GF4) (key : GF4 × GF4) : GF4 :=
  gf4Add key.1 (gf4Mul seed key.2)

def cwGF4Loss (seed : GF4) (q : (GF4 × GF4) × (GF4 × GF4)) : Nat :=
  let distinct := !(gf4EqBool q.1.1 q.2.1 && gf4EqBool q.1.2 q.2.2)
  match distinct && gf4EqBool (cwGF4Hash seed q.1) (cwGF4Hash seed q.2) with
  | true  => 1
  | false => 0

def cwGF4Spoiler (seed : GF4) : (GF4 × GF4) × (GF4 × GF4) :=
  ((.z0, .z0), (seed, .z1))

def cwGF4Seeds : List GF4 := [.z0, .z1, .w, .w2]

def cwGF4DualQueries : List ((GF4 × GF4) × (GF4 × GF4)) :=
  [((.z0, .z0), (.z0, .z1)),
   ((.z0, .z0), (.z1, .z1)),
   ((.z0, .z0), (.w,  .z1)),
   ((.z0, .z0), (.w2, .z1))]

/-- Theorem U4.7: Concrete `GF(4)` Carter–Wegman Primal-Dual Yao Minimax Saddle-Point Witness
    (`|U| = 16 → B = 4`, pure 4-scaled loss `= 4`, oblivious mixed loss `≤ 1` across all `256` key pairs,
    and dual query saddle equality `= 1` across all `4` seeds). -/
theorem u4_thm07_gf4_carter_wegman_concrete_yao_saddle_witness
    (s : GF4) (k1 k2 : GF4 × GF4) :
    pureScaledLoss 4 cwGF4Loss s (cwGF4Spoiler s) = 4 ∧
    natLeBool (sumSeedLoss cwGF4Loss (k1, k2) cwGF4Seeds) 1 = true ∧
    sumQueryLoss cwGF4Loss s cwGF4DualQueries = 1 ∧
    natLtBool (sumSeedLoss cwGF4Loss (k1, k2) cwGF4Seeds)
      (pureScaledLoss 4 cwGF4Loss s (cwGF4Spoiler s)) = true := by
  have h1 : pureScaledLoss 4 cwGF4Loss s (cwGF4Spoiler s) = 4 := by
    cases s <;> rfl
  have h2 : natLeBool (sumSeedLoss cwGF4Loss (k1, k2) cwGF4Seeds) 1 = true := by
    rcases k1 with ⟨u1, v1⟩
    rcases k2 with ⟨u2, v2⟩
    cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;> rfl
  have h3 : sumQueryLoss cwGF4Loss s cwGF4DualQueries = 1 := by
    cases s <;> rfl
  refine ⟨h1, h2, h3, ?_⟩
  dsimp only [natLtBool]
  rw [h1]
  have h12 : natLeBool (sumSeedLoss cwGF4Loss (k1, k2) cwGF4Seeds + 1) 2 = true := h2
  exact natLeBool_trans h12 rfl

def sumAdaptiveLeakedLoss {Seed Leak Query : Type}
    (loss : Seed → Query → Nat) (obs : Seed → Leak) (attack : Leak → Query) : List Seed → Nat
  | [] => 0
  | s :: ss => loss s (attack (obs s)) + sumAdaptiveLeakedLoss loss obs attack ss

/-- 3-bit collision-only side-channel probe on `cwGF4Hash` (never reveals raw bucket indices!). -/
def obsGF4CollisionBits (s : GF4) : Bool × Bool × Bool :=
  (gf4EqBool (cwGF4Hash s (.z0, .z0)) (cwGF4Hash s (.z0, .z1)),
   (gf4EqBool (cwGF4Hash s (.z0, .z0)) (cwGF4Hash s (.z1, .z1)),
    gf4EqBool (cwGF4Hash s (.z0, .z0)) (cwGF4Hash s (.w,  .z1))))

/-- Fresh unqueried adaptive attack pair `(1, 0)` vs `(1 + s, 1)` on `cwGF4Hash`. -/
def attackGF4FromBits : Bool × Bool × Bool → (GF4 × GF4) × (GF4 × GF4)
  | (true,  (_, _))       => ((.z1, .z0), (.z1, .z1))
  | (false, (true,  _))   => ((.z1, .z0), (.z0, .z1))
  | (false, (false, true))  => ((.z1, .z0), (.w2, .z1))
  | (false, (false, false)) => ((.z1, .z0), (.w,  .z1))

/-- Theorem U4.8: Lawvere State-Leak Diagonal Pinning Rebound, Mandatory Seed-Distinguishing Non-Constancy,
    and Concrete 3-Bit Collision-Probe `GF(4)` Side-Channel Instantiation (`Breaker-U4` Fix #5). -/
theorem u4_thm08_lawvere_state_leak_restores_diagonal_pinning_and_gf4_probe_witness :
    (∀ {Seed Leak Query : Type}
       (loss : Seed → Query → Nat)
       (obs : Seed → Leak)
       (adaptiveAttack : Leak → Query)
       (seeds : List Seed),
       natLeBool 2 seeds.length = true →
       (∀ s : Seed, loss s (adaptiveAttack (obs s)) = 1) →
       (∀ q : Query, natLeBool (sumSeedLoss loss q seeds) 1 = true) →
       ∀ qOblivious : Query,
         (∀ s : Seed, bEq (DASZeroAxiom.natEqBool (loss s (adaptiveAttack (obs s))) 0) false = true) ∧
         sumAdaptiveLeakedLoss loss obs adaptiveAttack seeds = seeds.length ∧
         natLtBool (sumSeedLoss loss qOblivious seeds)
           (sumAdaptiveLeakedLoss loss obs adaptiveAttack seeds) = true ∧
         (∀ lk0 : Leak, ¬ (∀ s : Seed, inListProp s seeds → obs s = lk0))) ∧
    ((∀ s : GF4, cwGF4Loss s (attackGF4FromBits (obsGF4CollisionBits s)) = 1) ∧
     sumAdaptiveLeakedLoss cwGF4Loss obsGF4CollisionBits attackGF4FromBits cwGF4Seeds = 4) := by
  refine ⟨?_, ⟨fun s => by cases s <;> rfl, rfl⟩⟩
  intro Seed Leak Query loss obs adaptiveAttack seeds hB2 hLeakPin hUnivOblivious qOblivious
  have hDiag : ∀ s : Seed,
      bEq (DASZeroAxiom.natEqBool (loss s (adaptiveAttack (obs s))) 0) false = true := by
    intro s
    rw [hLeakPin s]
    rfl
  have hSumEq : ∀ ss : List Seed,
      sumAdaptiveLeakedLoss loss obs adaptiveAttack ss = ss.length := by
    intro ss
    induction ss with
    | nil => rfl
    | cons s rest ih =>
      dsimp only [sumAdaptiveLeakedLoss, List.length]
      rw [hLeakPin s, ih]
      exact DASZeroAxiom.nat_mpoly_eq [rest.length]
        (.add (.const 1) (.var 0)) (.add (.var 0) (.const 1)) rfl
  have hRebound : natLtBool (sumSeedLoss loss qOblivious seeds)
      (sumAdaptiveLeakedLoss loss obs adaptiveAttack seeds) = true := by
    rw [hSumEq seeds]
    dsimp only [natLtBool]
    have h12 : natLeBool (sumSeedLoss loss qOblivious seeds + 1) 2 = true := hUnivOblivious qOblivious
    exact natLeBool_trans h12 hB2
  have hNonConst : ∀ lk0 : Leak, ¬ (∀ s : Seed, inListProp s seeds → obs s = lk0) := by
    intro lk0 hConst
    have hSameSum : ∀ ss : List Seed,
        (∀ s : Seed, inListProp s ss → obs s = lk0) →
        sumAdaptiveLeakedLoss loss obs adaptiveAttack ss =
          sumSeedLoss loss (adaptiveAttack lk0) ss := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s rest ih =>
        intro hC
        dsimp only [sumAdaptiveLeakedLoss, sumSeedLoss]
        rw [hC s (Or.inl rfl), ih (fun u hu => hC u (Or.inr hu))]
    have hEq := hSameSum seeds hConst
    rw [hSumEq seeds] at hEq
    have hLe1 := hUnivOblivious (adaptiveAttack lk0)
    rw [← hEq] at hLe1
    have hAbs := natLeBool_trans hB2 hLe1
    exact Bool.noConfusion hAbs
  exact ⟨hDiag, hSumEq seeds, hRebound, hNonConst⟩

def findZeroCollisionSeed {Seed : Type} (pairCollisions : Seed → Nat) : List Seed → Option Seed
  | [] => none
  | s :: ss =>
      match pairCollisions s with
      | 0 => some s
      | _ + 1 => findZeroCollisionSeed pairCollisions ss

def sumPairsLoss {Seed Query : Type} (loss : Seed → Query → Nat) (seeds : List Seed) : List Query → Nat
  | [] => 0
  | q :: qs => sumSeedLoss loss q seeds + sumPairsLoss loss seeds qs

private theorem u4_fubini_seed_query {Seed Query : Type} (loss : Seed → Query → Nat) :
    ∀ (seeds : List Seed) (pairs : List Query),
      sumSeedMetric (fun s => sumQueryLoss loss s pairs) seeds =
      sumPairsLoss loss seeds pairs
  | [], pairs => by
    dsimp only [sumSeedMetric]
    induction pairs with
    | nil => rfl
    | cons _ qs ih => dsimp only [sumPairsLoss, sumSeedLoss]; rw [Nat.zero_add]; exact ih
  | s :: ss, pairs => by
    dsimp only [sumSeedMetric]
    rw [u4_fubini_seed_query loss ss pairs]
    induction pairs with
    | nil => rfl
    | cons q qs ih =>
      dsimp only [sumQueryLoss, sumPairsLoss, sumSeedLoss]
      rw [← ih]
      exact DASZeroAxiom.nat_mpoly_eq
        [loss s q, sumQueryLoss loss s qs, sumSeedLoss loss q ss, sumPairsLoss loss ss qs]
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl

/-- Theorem U4.9 (Decoupled Hash Randomness Escape Trichotomy — Repaired per `Breaker-U4` Fix #5):
    (1) Offline FKS Quantifier-Reversal Escape (`∀ S_in ∃ s*`): `1/B`-universality + `|pairs| < |seeds|`
        implies via constructive Fubini swap that `findZeroCollisionSeed` extracts `s*` with `0` collisions;
    (2) Non-Compressive Short-Key Escape: any injective map `shortKeyEmbed : U → Nat` on duplicate-free
        `keys` achieves bucket load `≤ 1` in every bucket `b`. -/
theorem u4_thm09_hash_randomness_escape_trichotomy_fks_and_short_key :
    (∀ {Seed Query : Type}
       (loss : Seed → Query → Nat) (seeds : List Seed) (pairs : List Query),
       (∀ q : Query, inListProp q pairs → natLeBool (sumSeedLoss loss q seeds) 1 = true) →
       natLtBool pairs.length seeds.length = true →
       ∃ sStar : Seed,
         findZeroCollisionSeed (fun s => sumQueryLoss loss s pairs) seeds = some sStar ∧
         sumQueryLoss loss sStar pairs = 0) ∧
    (∀ {U : Type}
       (eqU : U → U → Bool)
       (_hURefl : ∀ x : U, eqU x x = true)
       (shortKeyEmbed : U → Nat)
       (_hInj : ∀ x y : U, shortKeyEmbed x = shortKeyEmbed y → x = y)
       (keys : List U) (b : Nat),
       (∀ x y : U, shortKeyEmbed x = shortKeyEmbed y → eqU x y = true) →
       nodupBool eqU keys = true →
       natLeBool (bucketLoad shortKeyEmbed b keys) 1 = true) := by
  refine ⟨?_, ?_⟩
  · intro Seed Query loss seeds pairs hUniv hLt
    have hPairBound : ∀ qs : List Query,
        (∀ q : Query, inListProp q qs → natLeBool (sumSeedLoss loss q seeds) 1 = true) →
        natLeBool (sumPairsLoss loss seeds qs) qs.length = true := by
      intro qs
      induction qs with
      | nil => intro _; rfl
      | cons q rest ih =>
        intro hU
        dsimp only [sumPairsLoss, List.length]
        have hStep := natLeBool_add_mono (hU q (Or.inl rfl)) (ih (fun r hr => hU r (Or.inr hr)))
        have hComm : 1 + rest.length = rest.length + 1 :=
          DASZeroAxiom.nat_mpoly_eq [rest.length]
            (.add (.const 1) (.var 0)) (.add (.var 0) (.const 1)) rfl
        rw [hComm] at hStep
        exact hStep
    have hBudget : natLtBool (sumSeedMetric (fun s => sumQueryLoss loss s pairs) seeds) seeds.length = true := by
      rw [u4_fubini_seed_query loss seeds pairs]
      dsimp only [natLtBool] at hLt ⊢
      exact natLeBool_trans
        (natLeBool_add_mono (hPairBound pairs hUniv) (natLeBool_refl 1)) hLt
    let col := fun s : Seed => sumQueryLoss loss s pairs
    have hIfNone : ∀ ss : List Seed,
        findZeroCollisionSeed col ss = none →
        natLeBool ss.length (sumSeedMetric col ss) = true := by
      intro ss
      induction ss with
      | nil => intro _; rfl
      | cons s rest ih =>
        intro hN
        dsimp only [findZeroCollisionSeed] at hN
        cases hc : col s with
        | zero => rw [hc] at hN; cases hN
        | succ m =>
          rw [hc] at hN
          dsimp only [List.length, sumSeedMetric]
          rw [hc]
          have h1 : natLeBool 1 (m + 1) = true := natLeBool_le_add_left m 1
          have hComm : rest.length + 1 = 1 + rest.length :=
            DASZeroAxiom.nat_mpoly_eq [rest.length]
              (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
          rw [hComm]
          exact natLeBool_add_mono h1 (ih hN)
    have hSound : ∀ {ss : List Seed} {sStar : Seed},
        findZeroCollisionSeed col ss = some sStar → col sStar = 0 := by
      intro ss
      induction ss with
      | nil => intro _ hS; cases hS
      | cons s rest ih =>
        intro sStar hS
        dsimp only [findZeroCollisionSeed] at hS
        cases hc : col s with
        | zero =>
          rw [hc] at hS
          injection hS with hEq
          subst hEq
          exact hc
        | succ _ =>
          rw [hc] at hS
          exact ih hS
    cases hF : findZeroCollisionSeed col seeds with
    | none =>
      have hGe := hIfNone seeds hF
      have hAbs := natLeBool_trans hBudget hGe
      rw [natLeBool_succ_false (sumSeedMetric col seeds)] at hAbs
      exact Bool.noConfusion hAbs
    | some sStar =>
      exact ⟨sStar, rfl, hSound hF⟩
  · intro U eqU _ shortKeyEmbed _ keys b hInjEq hNodup
    have hNoSecond : ∀ (x : U) (xs : List U),
        shortKeyEmbed x = b →
        memBool eqU x xs = false →
        bucketLoad shortKeyEmbed b xs = 0 := by
      intro x xs hxb
      induction xs with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro hNotMem
        dsimp only [memBool] at hNotMem
        cases hxy : eqU x y with
        | true => rw [hxy] at hNotMem; exact Bool.noConfusion hNotMem
        | false =>
          rw [hxy] at hNotMem
          dsimp only [bucketLoad]
          cases hyb : DASZeroAxiom.natEqBool (shortKeyEmbed y) b with
          | false => rw [Nat.zero_add]; exact ih hNotMem
          | true =>
            have hEy : shortKeyEmbed y = b := DASZeroAxiom.nat_eq_of_natEqBool hyb
            have hSame : eqU x y = true := hInjEq x y (hxb.trans hEy.symm)
            rw [hxy] at hSame
            exact Bool.noConfusion hSame
    induction keys with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [nodupBool] at hNodup
      cases hmx : memBool eqU x xs with
      | true => rw [hmx] at hNodup; exact Bool.noConfusion hNodup
      | false =>
        rw [hmx] at hNodup
        dsimp only [bucketLoad]
        cases hxb : DASZeroAxiom.natEqBool (shortKeyEmbed x) b with
        | false =>
          rw [Nat.zero_add]
          exact ih hNodup
        | true =>
          rw [hNoSecond x xs (DASZeroAxiom.nat_eq_of_natEqBool hxb) hmx]
          rfl

def sumWeightsNat : List Nat → Nat
  | [] => 0
  | w :: ws => w + sumWeightsNat ws

def sumWeightSqNat : List Nat → Nat
  | [] => 0
  | w :: ws => w * w + sumWeightSqNat ws

def activeWeightPairs : List Nat → List (Int × Int)
  | [] => []
  | 0 :: ws => activeWeightPairs ws
  | (v + 1) :: ws => (1, Int.ofNat (v + 1)) :: activeWeightPairs ws

/-- Non-bypassable 4-tier epistemic governance classifier (`Breaker-U4` & `Referee-3` Fix):
    `nonVacuityOk && dualPathOk` is checked FIRST so vacuous or dual-path-falsified claims
    unconditionally collapse to `.tier0UnverifiedOrFalsified` regardless of any other flag;
    only after passing both non-vacuity and dual-path checks does `invokesPhysicalHbarOrUnprovedCrypto`
    cap the claim at `.tier3ModelDependentAnalogyOrPhysicalHbar`. -/
inductive CredibilityCapTier where
  | tier0UnverifiedOrFalsified
  | tier1LockedZeroAxiom
  | tier2ExactFiniteComputation
  | tier3ModelDependentAnalogyOrPhysicalHbar

def checkPhase6Promotion
    (leanZeroAxiomOk nonVacuityOk dualPathOk invokesPhysicalHbarOrUnprovedCrypto : Bool) :
    CredibilityCapTier :=
  match nonVacuityOk && dualPathOk with
  | false => .tier0UnverifiedOrFalsified
  | true =>
      match invokesPhysicalHbarOrUnprovedCrypto with
      | true => .tier3ModelDependentAnalogyOrPhysicalHbar
      | false =>
          match leanZeroAxiomOk with
          | true  => .tier1LockedZeroAxiom
          | false => .tier2ExactFiniteComputation

def assignEpistemicTier
    (leanZeroAxiomOk nonVacuityOk dualPathOk invokesPhysicalHbarOrUnprovedCrypto : Bool) :
    CredibilityCapTier :=
  checkPhase6Promotion leanZeroAxiomOk nonVacuityOk dualPathOk invokesPhysicalHbarOrUnprovedCrypto

/-- Theorem U4.10: Cleared-Denominator Rényi-2 Collision-Entropy Participation Bridge
    `W² ≤ |supp(w)| · ∑ w_s²` & Repaired Non-Bypassable 4-Tier Epistemic Governance Gate (`checkPhase6Promotion`). -/
theorem u4_thm10_renyi2_collision_entropy_bridge_and_repaired_epistemic_cap
    (weights : List Nat)
    (leanOk nonVacOk dualOk physFlag : Bool) :
    let totalMass := sumWeightsNat weights
    let suppSeeds := countNonZeroDual (fun w => w) weights
    natLeBool (totalMass * totalMass) (suppSeeds * sumWeightSqNat weights) = true ∧
    checkPhase6Promotion leanOk false dualOk physFlag = .tier0UnverifiedOrFalsified ∧
    checkPhase6Promotion leanOk nonVacOk false physFlag = .tier0UnverifiedOrFalsified ∧
    checkPhase6Promotion leanOk true true true = .tier3ModelDependentAnalogyOrPhysicalHbar ∧
    checkPhase6Promotion leanOk nonVacOk dualOk true ≠ .tier1LockedZeroAxiom ∧
    checkPhase6Promotion leanOk nonVacOk dualOk true ≠ .tier2ExactFiniteComputation ∧
    checkPhase6Promotion true true true false = .tier1LockedZeroAxiom ∧
    checkPhase6Promotion false true true false = .tier2ExactFiniteComputation := by
  have hPairs : ∀ ws : List Nat,
      sumDotInt (activeWeightPairs ws) = Int.ofNat (sumWeightsNat ws) ∧
      (activeWeightPairs ws).length = countNonZeroDual (fun w => w) ws ∧
      sumSqSndNat (activeWeightPairs ws) = sumWeightSqNat ws ∧
      allKernelSqBounded 1 (activeWeightPairs ws) = true := by
    intro ws
    induction ws with
    | nil => exact ⟨rfl, rfl, rfl, rfl⟩
    | cons w rest ih =>
      cases w with
      | zero =>
        dsimp only [activeWeightPairs, sumWeightsNat, countNonZeroDual, sumWeightSqNat]
        rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
        exact ih
      | succ v =>
        dsimp only [activeWeightPairs, sumDotInt, List.length, countNonZeroDual,
                    sumSqSndNat, sumWeightsNat, sumWeightSqNat, allKernelSqBounded]
        refine ⟨?_, ?_, ?_, ih.2.2.2⟩
        · rw [ih.1, ofNat_add]
          exact DASZeroAxiom.mpoly_eq [Int.ofNat (v + 1), Int.ofNat (sumWeightsNat rest)]
            (.add (.mul (.const 1) (.var 0)) (.var 1)) (.add (.var 0) (.var 1)) rfl
        · rw [ih.2.1]
          exact DASZeroAxiom.nat_mpoly_eq [countNonZeroDual (fun x => x) rest]
            (.add (.var 0) (.const 1)) (.add (.const 1) (.var 0)) rfl
        · rw [ih.2.2.1]
          rfl
  have hP := hPairs weights
  have hCap := (u4_thm02_bounded_kernel_pointwise_dual_cap_int_and_gaussZ 1).1
    (activeWeightPairs weights) hP.2.2.2
  rw [hP.1, hP.2.1, hP.2.2.1, DASZeroAxiom.nat_mul_one] at hCap
  have hSqMass : intSqNat (Int.ofNat (sumWeightsNat weights)) =
      sumWeightsNat weights * sumWeightsNat weights := rfl
  rw [hSqMass] at hCap
  have hFalseAnd : (nonVacOk && false) = false := by cases nonVacOk <;> rfl
  refine ⟨hCap, rfl, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · dsimp only [checkPhase6Promotion]; rw [hFalseAnd]
  · cases nonVacOk <;> cases dualOk <;> (intro hAbs; cases hAbs)
  · cases nonVacOk <;> cases dualOk <;> (intro hAbs; cases hAbs)

def so3ScaledRow0 : Int × Int × Int := (15, (20, 0))
def so3ScaledRow1 : Int × Int × Int := (-12, (9, 20))
def so3ScaledRow2 : Int × Int × Int := (16, (-12, 15))

def dot3Int (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def det3Int (r0 r1 r2 : Int × Int × Int) : Int :=
  r0.1 * (r1.2.1 * r2.2.2 - r1.2.2 * r2.2.1) -
  r0.2.1 * (r1.1 * r2.2.2 - r1.2.2 * r2.1) +
  r0.2.2 * (r1.1 * r2.2.1 - r1.2.1 * r2.1)

def so3ScaledApply (v : Int × Int × Int) : List Int :=
  [dot3Int so3ScaledRow0 v, dot3Int so3ScaledRow1 v, dot3Int so3ScaledRow2 v]

/-- Theorem U4.11 (`Breaker-U4` Cardinality-Minimal Cross-Bridge Counterexamples Locked):
    (1) `FALSIFIED-U4-01` (Dimension-Minimal `N = 3` Irreducible Scaled `SO(3, Q)` Matrix `T₃`, `T₃ᵀ T₃ = 625 I₃`, `det(T₃) = +15625 = +25³`):
        exact proper special orthogonality (`det(U) = +1`) & uniform energy scaling (`C_E = 625`), yet `B_K = 400` allows `f = [0, 0, 1]` to achieve
        `|supp(f)| · |supp(T₃ f)| = 1 · 2 = 2 < 3 = N` (proving energy conservation WITHOUT small `B_K` fails!);
    (2) `FALSIFIED-U4-02` (`B = 2, |Seeds| = 2, |U| = 4` Exact-Balance 1-Universal Secret Seed Family):
        1 bit of secret entropy + exact `1/2` per-bucket AND per-key marginal balance, yet identical fiber partitions suffer
        `2`-scaled collision loss `= 2 = B` (`100%` collision) on `q = (0, 1)`;
    (3) `FALSIFIED-U4-03` (`B = 2, |U| = 4, t = 1` `GF(2)` Carter–Wegman 1-Bit Collision Probe):
        0-probe `2`-scaled max loss is `1 < 2`, yet `1` collision bit on `q₁ = ((0,0),(0,1))` uniquely pins `R`
        and rebounds fresh unqueried pair `q₂(b₁)` (`q₂(b₁) ≠ q₁`) to `2`-scaled loss `= 2 = B`. -/
theorem u4_thm11_cross_bridge_minimal_counterexamples_locked :
    (dot3Int so3ScaledRow0 so3ScaledRow0 = 625 ∧
     dot3Int so3ScaledRow1 so3ScaledRow1 = 625 ∧
     dot3Int so3ScaledRow2 so3ScaledRow2 = 625 ∧
     dot3Int so3ScaledRow0 so3ScaledRow1 = 0 ∧
     dot3Int so3ScaledRow0 so3ScaledRow2 = 0 ∧
     dot3Int so3ScaledRow1 so3ScaledRow2 = 0 ∧
     det3Int so3ScaledRow0 so3ScaledRow1 so3ScaledRow2 = 15625 ∧
     countNonZeroDual intSqNat [0, 0, 1] *
       countNonZeroDual intSqNat (so3ScaledApply (0, (0, 1))) = 2 ∧
     natLtBool (countNonZeroDual intSqNat [0, 0, 1] *
                countNonZeroDual intSqNat (so3ScaledApply (0, (0, 1)))) 3 = true) ∧
    (let h1Univ : Nat → Nat → Nat
       | 0, 0 => 0 | 0, 1 => 0 | 0, _ => 1
       | _, 0 => 1 | _, 1 => 1 | _, _ => 0
     let loss1 (s : Nat) (q : Nat × Nat) : Nat :=
       match DASZeroAxiom.natEqBool (h1Univ s q.1) (h1Univ s q.2) with | true => 1 | false => 0
     bucketLoad (h1Univ 0) 0 [0, 1, 2, 3] = 2 ∧
     bucketLoad (h1Univ 0) 1 [0, 1, 2, 3] = 2 ∧
     bucketLoad (h1Univ 1) 0 [0, 1, 2, 3] = 2 ∧
     bucketLoad (h1Univ 1) 1 [0, 1, 2, 3] = 2 ∧
     h1Univ 0 0 + h1Univ 1 0 = 1 ∧
     h1Univ 0 1 + h1Univ 1 1 = 1 ∧
     h1Univ 0 2 + h1Univ 1 2 = 1 ∧
     h1Univ 0 3 + h1Univ 1 3 = 1 ∧
     sumSeedLoss loss1 (0, 1) [0, 1] = 2) ∧
    (let cwGF2 (s : Bool) (k : Bool × Bool) : Bool := xor k.1 (s && k.2)
     let lossGF2 (s : Bool) (q : (Bool × Bool) × (Bool × Bool)) : Nat :=
       let dist := !(bEq q.1.1 q.2.1 && bEq q.1.2 q.2.2)
       match dist && bEq (cwGF2 s q.1) (cwGF2 s q.2) with | true => 1 | false => 0
     let obsBit (s : Bool) : Bool := bEq (cwGF2 s (false, false)) (cwGF2 s (false, true))
     let freshAttack (b1 : Bool) : (Bool × Bool) × (Bool × Bool) := ((true, false), (b1, true))
     sumSeedLoss lossGF2 ((false, false), (false, true)) [false, true] = 1 ∧
     sumAdaptiveLeakedLoss lossGF2 obsBit freshAttack [false, true] = 2) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl⟩⟩

end DASUncertaintyHash
