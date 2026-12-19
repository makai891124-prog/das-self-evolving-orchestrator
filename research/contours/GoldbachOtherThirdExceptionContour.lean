/-
Copyright (c) 2026 DAS Autonomous Cognitive-Core. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Contour Formalization for `L-goldbach-other-third-exception`

Exact Lean 4.36.0 reduction and Stern-exception certification for Christian Goldbach's
"other conjecture" (`p + 2a²`, OEIS A060003):

1. `ThirdExceptionTarget` and `TailThirdExceptionTarget`: exact equivalence decomposing the
   frozen target into the bounded region `n ≤ 5993` and the open tail `5993 < n`.
2. `thirdException_bounded_window_equiv`: exact finite-window reduction showing `n = p + 2a²`
   (`p` prime, `0 < a`) is equivalent to `∃ a ∈ Finset.Icc 1 (Nat.sqrt ((n - 3) / 2)), Nat.Prime (n - 2 * a ^ 2)`.
3. `stern_5777_no_rep` and `stern_5993_no_rep`: factor-certified, zero-`native_decide` proofs
   that `5777 = 53 * 109` and `5993 = 13 * 461` are odd composites admitting no representation
   `p + 2a²` (`a ≥ 1`).
4. `crt_single_slot_forcing`: constructive Chinese Remainder Theorem congruence construction
   proving that for any finite cutoff `K` and slot `1 ≤ t ≤ K`, there exist arbitrarily large
   odd composite numbers `n > 5993` with `n - 2a²` composite for all `1 ≤ a ≤ K, a ≠ t`,
   isolating the open Schinzel/Bunyakovsky frontier (`OPEN_FRONTIER_EQUIVALENCE`).
-/

namespace GoldbachOtherThirdExceptionContour

open Finset

/-- Frozen target predicate from `L-goldbach-other-third-exception`. -/
def ThirdExceptionTarget : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ Nat.Prime n → n ≠ 5777 → n ≠ 5993 →
    ∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2

/-- Tail restriction (`5993 < n`) of `ThirdExceptionTarget`. -/
def TailThirdExceptionTarget : Prop :=
  ∀ n : ℕ, 5993 < n → Odd n → ¬ Nat.Prime n →
    ∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2

/-- Bounded prefix (`n ≤ 5993`) of `ThirdExceptionTarget`. -/
def PrefixThirdExceptionTarget : Prop :=
  ∀ n : ℕ, n ≤ 5993 → Odd n → 1 < n → ¬ Nat.Prime n → n ≠ 5777 → n ≠ 5993 →
    ∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2

/-- Exact decomposition of `ThirdExceptionTarget` into bounded prefix `n ≤ 5993` and open tail
`5993 < n`. -/
theorem thirdException_iff_tail_and_prefix :
    ThirdExceptionTarget ↔ (TailThirdExceptionTarget ∧ PrefixThirdExceptionTarget) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro n hn hodd hnp
      exact h n hodd (by omega) hnp (by omega) (by omega)
    · intro n _ hodd h1 hnp h1' h2'
      exact h n hodd h1 hnp h1' h2'
  · rintro ⟨htail, hpre⟩ n hodd h1 hnp h5777 h5993
    by_cases hn : n ≤ 5993
    · exact hpre n hn hodd h1 hnp h5777 h5993
    · exact htail n (by omega) hodd hnp

/-- Exact bounded-window characterization of Goldbach-other representability for odd `n`. -/
theorem thirdException_bounded_window_equiv (n : ℕ) (hodd : Odd n) :
    (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2) ↔
      ∃ a ∈ Finset.Icc 1 (Nat.sqrt ((n - 3) / 2)), Nat.Prime (n - 2 * a ^ 2) := by
  constructor
  · rintro ⟨p, a, hp, ha, heq⟩
    have hp3 : 3 ≤ p := by
      rcases eq_or_ne p 2 with rfl | hp2
      · obtain ⟨k, hk⟩ := hodd
        omega
      · exact Nat.lt_of_le_of_ne hp.two_le hp2.symm |>.succ_le
    have hsq : a ^ 2 ≤ (n - 3) / 2 := by omega
    have hroot : a ≤ Nat.sqrt ((n - 3) / 2) := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, hroot⟩, ?_⟩
    have hsub : n - 2 * a ^ 2 = p := by omega
    rwa [hsub]
  · rintro ⟨a, ha, hp⟩
    rw [Finset.mem_Icc] at ha
    have hsq : a ^ 2 ≤ (n - 3) / 2 :=
      (Nat.pow_le_pow_left ha.2 2).trans (Nat.sqrt_le' ((n - 3) / 2))
    have hle : 2 * a ^ 2 ≤ n := by omega
    exact ⟨n - 2 * a ^ 2, a, hp, ha.1, (Nat.sub_add_cancel hle).symm⟩

/-! ## Certified Stern Exceptions `5777` and `5993` -/

private lemma not_prime_of_proper_dvd {d m : ℕ} (hd1 : 1 < d) (hdm : d < m) (hdvd : d ∣ m) :
    ¬ Nat.Prime m := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private def checkFactors (n : ℕ) (facs : List ℕ) : Bool :=
  (List.range facs.length).all fun idx =>
    let a := idx + 1
    let d := facs.getD idx 0
    decide (1 < d ∧ 2 * a ^ 2 + d < n ∧ (n - 2 * a ^ 2) % d = 0)

private lemma not_rep_of_checkFactors (n : ℕ) (facs : List ℕ) (hamax : n < 2 * (facs.length + 1) ^ 2 + 2)
    (hcheck : checkFactors n facs = true) :
    ¬ ∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2 := by
  rintro ⟨p, a, hp, ha, heq⟩
  have hle : a ≤ facs.length := by
    by_contra! hbig
    have hsq : (facs.length + 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hbig 2
    have hp2 := hp.two_le
    omega
  have hidx : a - 1 < facs.length := by omega
  have hall := hcheck
  unfold checkFactors at hall
  rw [List.all_eq_true] at hall
  have hmem := hall (a - 1) (List.mem_range.mpr hidx)
  simp only [decide_eq_true_eq] at hmem
  have ha1 : a - 1 + 1 = a := by omega
  rw [ha1] at hmem
  rcases hmem with ⟨hd1, hdn, hmod⟩
  have hdvd : facs.getD (a - 1) 0 ∣ p := by
    have hsub : n - 2 * a ^ 2 = p := by omega
    rw [← hsub]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hlt : facs.getD (a - 1) 0 < p := by omega
  exact not_prime_of_proper_dvd hd1 hlt hdvd hp

private def facs5777 : List ℕ :=
  [3, 3, 13, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 3, 7, 3, 3, 23, 3, 3, 5, 3, 3, 5, 3, 3, 7,
   3, 3, 41, 3, 3, 59, 3, 3, 5, 3, 3, 5, 3, 3, 13, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 3]

private def facs5993 : List ℕ :=
  [3, 3, 5, 3, 3, 31, 3, 3, 7, 3, 3, 5, 3, 3, 23, 3, 3, 5, 3, 3, 19, 3, 3, 47, 3, 3, 5,
   3, 3, 7, 3, 3, 5, 3, 3, 19, 3, 3, 13, 3, 3, 5, 3, 3, 29, 3, 3, 5, 3, 3, 7, 3, 3, 7]

private lemma check5777 : checkFactors 5777 facs5777 = true := by decide
private lemma check5993 : checkFactors 5993 facs5993 = true := by decide

/-- Exact factor-certified verification of Stern's first exception `5777 = 53 * 109`. -/
theorem stern_5777_no_rep :
    Odd 5777 ∧ 1 < 5777 ∧ ¬ Nat.Prime 5777 ∧
      ¬ ∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ 5777 = p + 2 * a ^ 2 := by
  refine ⟨⟨2888, rfl⟩, by decide, ?_, ?_⟩
  · exact not_prime_of_proper_dvd (d := 53) (by decide) (by decide) ⟨109, rfl⟩
  · exact not_rep_of_checkFactors 5777 facs5777 (by decide) check5777

/-- Exact factor-certified verification of Stern's second exception `5993 = 13 * 461`. -/
theorem stern_5993_no_rep :
    Odd 5993 ∧ 1 < 5993 ∧ ¬ Nat.Prime 5993 ∧
      ¬ ∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ 5993 = p + 2 * a ^ 2 := by
  refine ⟨⟨2996, rfl⟩, by decide, ?_, ?_⟩
  · exact not_prime_of_proper_dvd (d := 13) (by decide) (by decide) ⟨461, rfl⟩
  · exact not_rep_of_checkFactors 5993 facs5993 (by decide) check5993

/-! ## CRT Finite-Window Single-Slot Forcing (Schinzel/Bunyakovsky Frontier) -/

private noncomputable def nextPrime (m : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (m + 1)).choose

private lemma nextPrime_gt (m : ℕ) : m < nextPrime m := by
  have h := (Nat.exists_infinite_primes (m + 1)).choose_spec.1
  change m + 1 ≤ nextPrime m at h
  omega

private lemma nextPrime_prime (m : ℕ) : (nextPrime m).Prime :=
  (Nat.exists_infinite_primes (m + 1)).choose_spec.2

private noncomputable def primeSeq (B : ℕ) : ℕ → ℕ
  | 0 => nextPrime B
  | k + 1 => nextPrime (primeSeq B k)

private lemma primeSeq_strictMono (B : ℕ) : StrictMono (primeSeq B) :=
  strictMono_nat_of_lt_succ fun k => nextPrime_gt (primeSeq B k)

private lemma primeSeq_prime (B k : ℕ) : (primeSeq B k).Prime := by
  cases k with
  | zero => exact nextPrime_prime B
  | succ k => exact nextPrime_prime (primeSeq B k)

private lemma primeSeq_gt (B k : ℕ) : B < primeSeq B k := by
  induction k with
  | zero => exact nextPrime_gt B
  | succ k ih => exact lt_trans ih (nextPrime_gt (primeSeq B k))

private lemma crt_finset (S : Finset ℕ) (m a : ℕ → ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ S, Nat.ModEq (m i) x (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k s hk ih =>
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j) :=
      fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    obtain ⟨y, hy⟩ := ih hcop_s
    have hcop_k : Nat.Coprime (m k) (∏ i ∈ s, m i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hcop k (mem_insert_self k s) i (mem_insert_of_mem hi) (fun h => hk (h ▸ hi))
    let z := Nat.chineseRemainder hcop_k (a k) y
    refine ⟨z.val, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | his
    · exact z.property.1
    · exact (z.property.2.of_dvd (dvd_prod_of_mem m his)).trans (hy i his)

/-- For any finite index cutoff `K` and any designated slot `1 ≤ t ≤ K`, there exist a modulus
`M > 0`, residue `r`, and threshold `B ≥ 5993` such that every `n > B` with `n ≡ r [MOD M]`
is an odd composite avoiding ALL `p + 2a²` representations for `1 ≤ a ≤ K, a ≠ t`
(forcing representability onto the single remaining quadratic progression `n - 2t²` or `a > K`). -/
theorem crt_single_slot_forcing (K t : ℕ) (_ht1 : 1 ≤ t) (_htK : t ≤ K) :
    ∃ M r B : ℕ, 0 < M ∧ 5993 ≤ B ∧
      ∀ n : ℕ, B < n → Nat.ModEq M n r →
        (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
        ∀ a : ℕ, 1 ≤ a → a ≤ K → a ≠ t →
          1 < n - 2 * a ^ 2 ∧ ¬ Nat.Prime (n - 2 * a ^ 2) := by
  classical
  let P := primeSeq (2 * K ^ 2 + 2)
  have hP_prime : ∀ i, (P i).Prime := primeSeq_prime _
  have hP_gt : ∀ i, 2 * K ^ 2 + 2 < P i := primeSeq_gt _
  have hP_mono : StrictMono P := primeSeq_strictMono _
  let I : Finset ℕ := (Finset.range (K + 1)).erase t
  have h0I : 0 ∈ I := by simp [I]; omega
  have hK1_not_I : K + 1 ∉ I := by simp [I]
  let Q : ℕ := ∏ i ∈ I, P i
  have hQ_pos : 0 < Q := by
    dsimp [Q]
    induction I using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk]
      exact Nat.mul_pos (hP_prime k).pos ih
  let M : ℕ := 2 * Q
  have hM_pos : 0 < M := by omega
  let S : Finset ℕ := insert (K + 1) I
  let modFn : ℕ → ℕ := fun i => if i = K + 1 then 2 else P i
  let remFn : ℕ → ℕ := fun i => if i = K + 1 then 1 else 2 * i ^ 2
  have hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (modFn i) (modFn j) := by
    intro i _ j _ hij
    by_cases hi : i = K + 1 <;> by_cases hj : j = K + 1
    · exact absurd (hi.trans hj.symm) hij
    · simp only [modFn, hi, hj, ↓reduceIte]
      have hpj := hP_prime j
      have hgt : 2 < P j := by have := hP_gt j; omega
      exact (hpj.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega).symm
    · simp only [modFn, hi, hj, ↓reduceIte]
      have hpi := hP_prime i
      have hgt : 2 < P i := by have := hP_gt i; omega
      exact hpi.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega
    · simp only [modFn, hi, hj, ↓reduceIte]
      exact (Nat.coprime_primes (hP_prime i) (hP_prime j)).mpr (fun h => hij (hP_mono.injective h))
  obtain ⟨x, hx⟩ := crt_finset S modFn remFn hcop
  let r : ℕ := x % M
  let B : ℕ := max 5993 (2 * K ^ 2 + M)
  refine ⟨M, r, B, hM_pos, le_max_left _ _, ?_⟩
  intro n hBn hnM
  have hn_lt : 2 * K ^ 2 + M < n := lt_of_le_of_lt (le_max_right _ _) hBn
  have hM_dvd : ∀ i ∈ I, P i ∣ M := fun i hi =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem P hi) 2
  have h2_dvd_M : 2 ∣ M := ⟨Q, rfl⟩
  have hxn : Nat.ModEq M n x := hnM.trans (Nat.mod_modEq x M)
  have hMod_odd : Nat.ModEq 2 n 1 := by
    have h1 := hxn.of_dvd h2_dvd_M
    have h2 := hx (K + 1) (mem_insert_self _ _)
    simp only [modFn, remFn, ↓reduceIte] at h2
    exact h1.trans h2
  have hOdd : Odd n := by
    rw [Nat.odd_iff]
    exact hMod_odd
  have hMod_P : ∀ i ∈ I, Nat.ModEq (P i) n (2 * i ^ 2) := by
    intro i hi
    have hi_ne : i ≠ K + 1 := fun h => hK1_not_I (h ▸ hi)
    have h1 := hxn.of_dvd (hM_dvd i hi)
    have h2 := hx i (mem_insert_of_mem hi)
    simp only [modFn, remFn, hi_ne, ↓reduceIte] at h2
    exact h1.trans h2
  have h0_dvd : P 0 ∣ n := by
    have h := hMod_P 0 h0I
    simpa using (Nat.modEq_zero_iff_dvd.mp h)
  have hP0_gt : 1 < P 0 := by have := hP_gt 0; omega
  have hP0_lt : P 0 < n := by
    have hle : P 0 ≤ M := Nat.le_of_dvd hM_pos (hM_dvd 0 h0I)
    omega
  refine ⟨⟨hOdd, by omega, not_prime_of_proper_dvd hP0_gt hP0_lt h0_dvd⟩, ?_⟩
  intro a ha1 haK hat
  have haI : a ∈ I := Finset.mem_erase.mpr ⟨hat, Finset.mem_range.mpr (by omega)⟩
  have ha_sq : 2 * a ^ 2 ≤ 2 * K ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left haK 2)
  have hPa_le : P a ≤ M := Nat.le_of_dvd hM_pos (hM_dvd a haI)
  have hPa_gt : 1 < P a := by have := hP_gt a; omega
  have hPa_lt : P a < n - 2 * a ^ 2 := by omega
  have hPa_dvd : P a ∣ n - 2 * a ^ 2 :=
    (Nat.modEq_iff_dvd' (by omega : 2 * a ^ 2 ≤ n)).mp (hMod_P a haI).symm
  exact ⟨by omega, not_prime_of_proper_dvd hPa_gt hPa_lt hPa_dvd⟩

end GoldbachOtherThirdExceptionContour
