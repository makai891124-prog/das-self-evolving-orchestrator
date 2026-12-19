import Mathlib
import Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure
import Conjectures.FiveFlow.NashWilliamsTutteAndJaegerFourEcElimination
import Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity
import Conjectures.FiveFlow.CyclicSixCubicEndpoint
import Conjectures.FiveFlow.IntegerModularEquivalence

namespace FiveFlowParentBridge

private abbrev K : Type := ZMod 5

private noncomputable abbrev ZI (V E : Type) [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
  ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))

private abbrev IntGood (V E : Type) [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → ℤ) : Prop :=
  (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)

private noncomputable abbrev BI (V E : Type) [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))

private abbrev Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)

private abbrev Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
    ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v

private noncomputable abbrev Cut (V E : Type) [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))

private abbrev KEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (r : ℕ) (t h : E → V) : Prop :=
  ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → r ≤ (Cut V E t h S).card

private abbrev Circ2 (V E : Type) [Fintype E] [DecidableEq V]
    (t h : E → V) (g : E → ZMod 2) : Prop :=
  ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
    (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)

private abbrev GirthGe (V E : Type) [Fintype E] [DecidableEq V]
    (r : ℕ) (t h : E → V) : Prop :=
  ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
    r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card

private abbrev IsCDTheta (V E : Type) (t h : E → V) : Prop :=
  ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
    (pe : ∀ i : Fin k, Fin (a i) → E)
    (pv : ∀ i : Fin k, Fin (a i + 1) → V),
    u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
    (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
    (∀ (i : Fin k) (r : Fin (a i)),
      (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
      (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
    Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
    (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
    (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
      0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
      pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
    (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)

private abbrev PlMap (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
  let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
  let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
  ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
    (∀ d : E × Bool, ep (σ d) = ep d) ∧
    (∀ v : V, ∃ d : E × Bool, ep d = v) ∧
    (∀ d₁ d₂ : E × Bool, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
    (∀ d₁ d₂ : E × Bool, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
    Function.Surjective face ∧
    (∀ d₁ d₂ : E × Bool, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
    (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2

private lemma bi_equiv {V₁ E₁ V₂ E₂ : Type}
    [Fintype E₁] [Fintype E₂] [DecidableEq V₁] [DecidableEq V₂]
    (t₁ h₁ : E₁ → V₁) (t₂ h₂ : E₂ → V₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (ht : ∀ e : E₁, t₂ (eE e) = eV (t₁ e))
    (hh : ∀ e : E₁, h₂ (eE e) = eV (h₁ e))
    (f : E₁ → K) (v : V₁) :
    BI V₂ E₂ t₂ h₂ (fun e => f (eE.symm e)) (eV v) = BI V₁ E₁ t₁ h₁ f v := by
  unfold BI
  refine (Fintype.sum_equiv eE _ _ ?_).symm
  intro e
  simp only [ht e, hh e, Equiv.symm_apply_apply, eV.apply_eq_iff_eq]

private lemma z5conn_of_equiv {V₁ E₁ V₂ E₂ : Type}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (t₁ h₁ : E₁ → V₁) (t₂ h₂ : E₂ → V₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (ht : ∀ e : E₁, t₂ (eE e) = eV (t₁ e))
    (hh : ∀ e : E₁, h₂ (eE e) = eV (h₁ e))
    (hz : Z5Conn V₁ E₁ t₁ h₁) : Z5Conn V₂ E₂ t₂ h₂ := by
  intro β₂ hβ₂
  have hβ₁ : ∑ v : V₁, β₂ (eV v) = (0 : K) := by
    rw [Fintype.sum_equiv eV (fun v => β₂ (eV v)) β₂ (fun _ => rfl)]
    exact hβ₂
  obtain ⟨f₁, hf₁nz, hf₁bi⟩ := hz (fun v => β₂ (eV v)) hβ₁
  refine ⟨fun e => f₁ (eE.symm e), fun e => hf₁nz (eE.symm e), ?_⟩
  intro v₂
  obtain ⟨v₁, rfl⟩ := eV.surjective v₂
  rw [bi_equiv t₁ h₁ t₂ h₂ eV eE ht hh f₁ v₁]
  exact hf₁bi v₁

private lemma full_of_equiv {V₁ E₁ V₂ E₂ : Type}
    [Fintype E₁] [Fintype E₂] [DecidableEq V₁] [DecidableEq V₂]
    (t₁ h₁ : E₁ → V₁) (t₂ h₂ : E₂ → V₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (ht : ∀ e : E₁, t₂ (eE e) = eV (t₁ e))
    (hh : ∀ e : E₁, h₂ (eE e) = eV (h₁ e))
    (hf : Full V₁ E₁ t₁ h₁) : Full V₂ E₂ t₂ h₂ := by
  obtain ⟨f₁, hf₁bi, hf₁nz⟩ := hf
  refine ⟨fun e => f₁ (eE.symm e), ?_, fun e => hf₁nz (eE.symm e)⟩
  intro v₂
  obtain ⟨v₁, rfl⟩ := eV.surjective v₂
  rw [bi_equiv t₁ h₁ t₂ h₂ eV eE ht hh f₁ v₁]
  exact hf₁bi v₁

private lemma z5conn_imp_full {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (hz : Z5Conn V E t h) : Full V E t h := by
  obtain ⟨f, hfnz, hfbi⟩ := hz (fun _ => (0 : K)) (by simp)
  exact ⟨f, hfbi, hfnz⟩

private lemma z5conn_of_card_le_one {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (hc : Fintype.card V ≤ 1) : Z5Conn V E t h := by
  intro β hβ
  have h1nz : (1 : K) ≠ 0 := by decide
  refine ⟨fun _ => (1 : K), fun _ => h1nz, ?_⟩
  intro v
  have hall : ∀ w : V, w = v := fun w => Fintype.card_le_one_iff.mp hc w v
  have hBI : BI V E t h (fun _ => (1 : K)) v = (0 : K) := by
    unfold BI
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [hall (t e), hall (h e), ↓reduceIte, sub_self]
  have hβv : β v = (0 : K) := by
    have hsum : ∑ w : V, β w = β v :=
      Finset.sum_eq_single v (fun w _ hw => False.elim (hw (hall w)))
        (fun hv => False.elim (hv (Finset.mem_univ v)))
    rw [← hsum, hβ]
  rw [hBI, hβv]

private lemma loop_equiv {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) :
    (Z5Conn V E t h ↔ Z5Conn V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1)) ∧
    (Full V E t h ↔ Full V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1)) := by
  have hT := Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure.1 V E t h
  simpa [Z5Conn, Full, BI, K] using hT

private lemma contract_equiv {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (S : Finset V) (H : Finset E) (hS : S.Nonempty)
    (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S)
    (hZ : Z5Conn {v : V // v ∈ S} {e : E // e ∈ H}
      (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) :
    let Q : Type := Option {v : V // v ∉ S}
    let q : V → Q := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
    let E' : Type := {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
    (Z5Conn V E t h ↔ Z5Conn Q E' (fun e => q (t e.1)) (fun e => q (h e.1))) ∧
    (Full V E t h ↔ Full Q E' (fun e => q (t e.1)) (fun e => q (h e.1))) := by
  have hT := Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure.2.1
    V E t h S H hS hH
  simpa [Z5Conn, Full, BI, K] using hT (by simpa [Z5Conn, BI, K] using hZ)

private lemma z5conn_of_isCDTheta {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (hTh : IsCDTheta V E t h) : Z5Conn V E t h := by
  have hT := Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure.2.2.1 V E t h
  simpa [Z5Conn, BI, K] using hT (by simpa [IsCDTheta] using hTh)

private lemma z5conn_of_planar3EC {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (t h : E → V)
    (h3 : KEC V E 3 t h) (hP : PlMap V E t h) : Z5Conn V E t h := by
  have hT := Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity V E t h
  exact (by simpa [Z5Conn, BI, K] using
    (hT (by simpa [KEC, Cut] using h3) (by simpa [PlMap] using hP)).1)

private lemma full_iff_intGood {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (t h : E → V) :
    (∃ r : E → ℤ, IntGood V E t h r) ↔ Full V E t h := by
  have hT := Conjectures.FiveFlow.IntegerModularEquivalence V E t h
  simpa [IntGood, ZI, Full, BI, K] using hT

private lemma full_of_fourEC {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (t h : E → V) (h4 : KEC V E 4 t h) : Full V E t h := by
  have hT := Conjectures.FiveFlow.NashWilliamsTutteAndJaegerFourEcElimination.2.2 V E t h
  have hInt : ∃ r : E → ℤ, IntGood V E t h r := by
    simpa [IntGood, ZI] using hT (by simpa [KEC, Cut] using h4)
  exact (full_iff_intGood t h).mp hInt

private lemma card_option_compl_lt {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (h2 : 2 ≤ S.card) :
    Fintype.card (Option {v : V // v ∉ S}) < Fintype.card V := by
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : S.card ≤ Fintype.card V := S.card_le_univ
  omega

-- ============================================================================
-- PART 2: Unconditional 4-EC Quotient Fiber-Contraction Lifting
-- ============================================================================

private lemma fiber_card_one_after_contract {V Q : Type} [Fintype V] [DecidableEq V] [DecidableEq Q]
    (q : V → Q) (x₀ x : Q) (hxx₀ : x ≠ x₀)
    (S₀ : Finset V) (hS₀ : S₀ = Finset.univ.filter (fun v : V => q v = x₀)) (hS₀ne : S₀.Nonempty)
    (h1 : (Finset.univ.filter (fun v : V => q v = x)).card = 1) :
    let V₁ : Type := Option {v : V // v ∉ S₀}
    let q₁ : V₁ → Q := fun u => match u with | none => x₀ | some v => q v.1
    (Finset.univ.filter (fun u : V₁ => q₁ u = x)).card = 1 := by
  intro V₁ q₁
  have hbi : (Finset.univ.filter (fun u : V₁ => q₁ u = x)).card =
      (Finset.univ.filter (fun v : V => q v = x)).card := by
    refine Finset.card_bij (fun (u : V₁) (_ : u ∈ _) => match u with
      | none => hS₀ne.choose
      | some v => v.1) ?_ ?_ ?_
    · intro u hu
      cases u with
      | none =>
        have := (Finset.mem_filter.mp hu).2
        exact False.elim (hxx₀ this.symm)
      | some v =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      cases u₁ with
      | none => exact False.elim (hxx₀ (Finset.mem_filter.mp hu₁).2.symm)
      | some v₁ =>
        cases u₂ with
        | none => exact False.elim (hxx₀ (Finset.mem_filter.mp hu₂).2.symm)
        | some v₂ => exact congrArg some (Subtype.ext heq)
    · intro v hv
      have hvnot : v ∉ S₀ := by
        intro hvS₀
        rw [hS₀] at hvS₀
        have hqx : q v = x := (Finset.mem_filter.mp hv).2
        have hqx₀ : q v = x₀ := (Finset.mem_filter.mp hvS₀).2
        exact hxx₀ (hqx.symm.trans hqx₀)
      exact ⟨some ⟨v, hvnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hv).2⟩, rfl⟩
  rw [hbi, h1]

private lemma fiber_z5conn_after_contract {V E Q : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q]
    (t h : E → V) (q : V → Q) (x₀ x : Q) (hxx₀ : x ≠ x₀)
    (S₀ : Finset V) (hS₀ : S₀ = Finset.univ.filter (fun v : V => q v = x₀))
    (H : Finset E)
    (hH : ∀ e ∈ H, t e ∈ Finset.univ.filter (fun v : V => q v = x) ∧
      h e ∈ Finset.univ.filter (fun v : V => q v = x))
    (hZ : Z5Conn {v : V // v ∈ Finset.univ.filter (fun v : V => q v = x)} {e : E // e ∈ H}
      (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) :
    let V₁ : Type := Option {v : V // v ∉ S₀}
    let p : V → V₁ := fun v => if hv : v ∈ S₀ then none else some ⟨v, hv⟩
    let E₁ : Type := {e : E // ¬ (t e ∈ S₀ ∧ h e ∈ S₀)}
    let q₁ : V₁ → Q := fun u => match u with | none => x₀ | some v => q v.1
    let Sx₁ : Finset V₁ := Finset.univ.filter (fun u : V₁ => q₁ u = x)
    ∃ (H₁ : Finset E₁) (hH₁ : ∀ e ∈ H₁, p (t e.1) ∈ Sx₁ ∧ p (h e.1) ∈ Sx₁),
      Z5Conn {u : V₁ // u ∈ Sx₁} {e : E₁ // e ∈ H₁}
        (fun e => ⟨p (t e.1.1), (hH₁ e.1 e.2).1⟩) (fun e => ⟨p (h e.1.1), (hH₁ e.1 e.2).2⟩) := by
  intro V₁ p E₁ q₁ Sx₁
  let Sx : Finset V := Finset.univ.filter (fun v : V => q v = x)
  let H₁ : Finset E₁ := Finset.univ.filter (fun e : E₁ => e.1 ∈ H)
  have hvnot : ∀ v : V, v ∈ Sx → v ∉ S₀ := by
    intro v hv hvS₀
    rw [hS₀] at hvS₀
    exact hxx₀ ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hvS₀).2)
  have hH₁ : ∀ e ∈ H₁, p (t e.1) ∈ Sx₁ ∧ p (h e.1) ∈ Sx₁ := by
    intro e he
    have heH : e.1 ∈ H := (Finset.mem_filter.mp he).2
    have htSx : t e.1 ∈ Sx := (hH e.1 heH).1
    have hhSx : h e.1 ∈ Sx := (hH e.1 heH).2
    have htnot : t e.1 ∉ S₀ := hvnot (t e.1) htSx
    have hhnot : h e.1 ∉ S₀ := hvnot (h e.1) hhSx
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [p, htnot, q₁, (Finset.mem_filter.mp htSx).2]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [p, hhnot, q₁, (Finset.mem_filter.mp hhSx).2]⟩⟩
  let eV : {v : V // v ∈ Sx} ≃ {u : V₁ // u ∈ Sx₁} :=
    { toFun := fun v => ⟨some ⟨v.1, hvnot v.1 v.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp v.2).2⟩⟩
      invFun := fun u => match hu : u.1 with
        | none => False.elim (hxx₀ (by
            have := (Finset.mem_filter.mp u.2).2
            rw [hu] at this; exact this.symm))
        | some v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp u.2).2
            rw [hu] at this; exact this⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by
        rcases u with ⟨u, hu⟩
        cases u with
        | none =>
          have := (Finset.mem_filter.mp hu).2
          exact False.elim (hxx₀ this.symm)
        | some v => rfl }
  let eE : {e : E // e ∈ H} ≃ {e : E₁ // e ∈ H₁} :=
    { toFun := fun e =>
        have hne : ¬ (t e.1 ∈ S₀ ∧ h e.1 ∈ S₀) := fun hboth =>
          hvnot (t e.1) (hH e.1 e.2).1 hboth.1
        ⟨⟨e.1, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
      invFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htE : ∀ e : {e : E // e ∈ H},
      (⟨p (t (eE e).1.1), (hH₁ (eE e).1 (eE e).2).1⟩ : {u : V₁ // u ∈ Sx₁}) =
      eV ⟨t e.1, (hH e.1 e.2).1⟩ := by
    intro e
    apply Subtype.ext
    have hvn : t e.1 ∉ S₀ := hvnot (t e.1) (hH e.1 e.2).1
    change p (t e.1) = some ⟨t e.1, hvn⟩
    simp [p, hvn]
  have hhE : ∀ e : {e : E // e ∈ H},
      (⟨p (h (eE e).1.1), (hH₁ (eE e).1 (eE e).2).2⟩ : {u : V₁ // u ∈ Sx₁}) =
      eV ⟨h e.1, (hH e.1 e.2).2⟩ := by
    intro e
    apply Subtype.ext
    have hvn : h e.1 ∉ S₀ := hvnot (h e.1) (hH e.1 e.2).2
    change p (h e.1) = some ⟨h e.1, hvn⟩
    simp [p, hvn]
  refine ⟨H₁, hH₁, ?_⟩
  intro β₂ hβ₂
  have hβ₁ : ∑ v : {v : V // v ∈ Sx}, β₂ (eV v) = (0 : K) := by
    rw [Fintype.sum_equiv eV (fun v => β₂ (eV v)) β₂ (fun _ => rfl)]
    exact hβ₂
  obtain ⟨f₁, hf₁nz, hf₁bi⟩ := hZ (fun v => β₂ (eV v)) hβ₁
  refine ⟨fun e => f₁ (eE.symm e), fun e => hf₁nz (eE.symm e), fun u => ?_⟩
  obtain ⟨v, rfl⟩ := eV.surjective u
  rw [← hf₁bi v]
  refine (Fintype.sum_equiv eE _ _ ?_).symm
  intro e
  simp only [htE e, hhE e, Equiv.symm_apply_apply, eV.apply_eq_iff_eq]

private lemma full_of_z5conn_fibers :
    ∀ (n : ℕ) (V E Q : Type) [Fintype V] [Fintype E] [Fintype Q]
      [DecidableEq V] [DecidableEq E] [DecidableEq Q]
      (t h : E → V) (q : V → Q),
      Fintype.card V = n →
      Function.Surjective q →
      (∀ x : Q,
        let Sx : Finset V := Finset.univ.filter (fun v : V => q v = x)
        Sx.card = 1 ∨
        ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
          Z5Conn {v : V // v ∈ Sx} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
      Full Q {e : E // q (t e) ≠ q (h e)} (fun e => q (t e.1)) (fun e => q (h e.1)) →
      Full V E t h := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E Q _ _ _ _ _ _ t h q hcard hsurj hfib hFullQ
    by_cases hall : ∀ x : Q, (Finset.univ.filter (fun v : V => q v = x)).card = 1
    · have hinj : Function.Injective q := by
        intro v₁ v₂ hv
        have h1 : (Finset.univ.filter (fun v : V => q v = q v₁)).card = 1 := hall (q v₁)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hv1 : v₁ ∈ ({w} : Finset V) := by
          rw [← hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hv2 : v₂ ∈ ({w} : Finset V) := by
          rw [← hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩
        rw [Finset.mem_singleton.mp hv1, Finset.mem_singleton.mp hv2]
      let eV : V ≃ Q := Equiv.ofBijective q ⟨hinj, hsurj⟩
      let eE : {e : E // q (t e) ≠ q (h e)} ≃ {e : E // t e ≠ h e} :=
        { toFun := fun e => ⟨e.1, fun hte => e.2 (congrArg q hte)⟩
          invFun := fun e => ⟨e.1, fun hqe => e.2 (hinj hqe)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hFullNL : Full V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1) :=
        full_of_equiv (fun e => q (t e.1)) (fun e => q (h e.1))
          (fun e => t e.1) (fun e => h e.1) eV.symm eE
          (fun e => (eV.symm_apply_apply (t e.1)).symm)
          (fun e => (eV.symm_apply_apply (h e.1)).symm) hFullQ
      exact (loop_equiv t h).2.mpr hFullNL
    · push Not at hall
      obtain ⟨x₀, hx₀ne1⟩ := hall
      let S₀ : Finset V := Finset.univ.filter (fun v : V => q v = x₀)
      have hS₀ne : S₀.Nonempty := by
        obtain ⟨v₀, hv₀⟩ := hsurj x₀
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
      have hS₀card2 : 2 ≤ S₀.card := by
        have hpos : 0 < S₀.card := hS₀ne.card_pos
        dsimp only [S₀] at *
        omega
      have hfib₀ : ∃ (H₀ : Finset E) (hH₀ : ∀ e ∈ H₀, t e ∈ S₀ ∧ h e ∈ S₀),
          Z5Conn {v : V // v ∈ S₀} {e : E // e ∈ H₀}
            (fun e => ⟨t e.1, (hH₀ e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH₀ e.1 e.2).2⟩) := by
        rcases hfib x₀ with h1 | hZ
        · exact False.elim (hx₀ne1 h1)
        · exact hZ
      obtain ⟨H₀, hH₀, hZ₀⟩ := hfib₀
      let V₁ : Type := Option {v : V // v ∉ S₀}
      let p : V → V₁ := fun v => if hv : v ∈ S₀ then none else some ⟨v, hv⟩
      let E₁ : Type := {e : E // ¬ (t e ∈ S₀ ∧ h e ∈ S₀)}
      let t₁ : E₁ → V₁ := fun e => p (t e.1)
      let h₁ : E₁ → V₁ := fun e => p (h e.1)
      have hEq := (contract_equiv t h S₀ H₀ hS₀ne hH₀ hZ₀).2
      rw [hEq]
      let q₁ : V₁ → Q := fun u => match u with | none => x₀ | some v => q v.1
      have hq₁p : ∀ v : V, q₁ (p v) = q v := by
        intro v
        by_cases hv : v ∈ S₀
        · simp only [p, hv, ↓reduceDIte, q₁]
          exact (Finset.mem_filter.mp hv).2.symm
        · simp only [p, hv, ↓reduceDIte, q₁]
      have hsurj₁ : Function.Surjective q₁ := by
        intro x
        obtain ⟨v, rfl⟩ := hsurj x
        exact ⟨p v, hq₁p v⟩
      have hfib₁ : ∀ x : Q,
          let Sx₁ : Finset V₁ := Finset.univ.filter (fun u : V₁ => q₁ u = x)
          Sx₁.card = 1 ∨
          ∃ (H : Finset E₁) (hH : ∀ e ∈ H, t₁ e ∈ Sx₁ ∧ h₁ e ∈ Sx₁),
            Z5Conn {u : V₁ // u ∈ Sx₁} {e : E₁ // e ∈ H}
              (fun e => ⟨t₁ e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h₁ e.1, (hH e.1 e.2).2⟩) := by
        intro x
        dsimp only
        by_cases hxx₀ : x = x₀
        · left
          subst x
          have hset : Finset.univ.filter (fun u : V₁ => q₁ u = x₀) = {none} := by
            ext u
            cases u with
            | none => simp [q₁]
            | some v =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                reduceCtorEq, iff_false, q₁]
              intro hqv
              exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩)
          rw [hset, Finset.card_singleton]
        · rcases hfib x with h1 | ⟨H, hH, hZ⟩
          · exact Or.inl (fiber_card_one_after_contract q x₀ x hxx₀ S₀ rfl hS₀ne h1)
          · exact Or.inr (fiber_z5conn_after_contract t h q x₀ x hxx₀ S₀ rfl H hH hZ)
      let eEQ : {e : E // q (t e) ≠ q (h e)} ≃ {e : E₁ // q₁ (t₁ e) ≠ q₁ (h₁ e)} :=
        { toFun := fun e =>
            have hne : ¬ (t e.1 ∈ S₀ ∧ h e.1 ∈ S₀) := by
              rintro ⟨htS, hhS⟩
              exact e.2 ((Finset.mem_filter.mp htS).2.trans (Finset.mem_filter.mp hhS).2.symm)
            ⟨⟨e.1, hne⟩, by simpa only [t₁, h₁, hq₁p] using e.2⟩
          invFun := fun e => ⟨e.1.1, by simpa only [t₁, h₁, hq₁p] using e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hFullQ₁ : Full Q {e : E₁ // q₁ (t₁ e) ≠ q₁ (h₁ e)}
          (fun e => q₁ (t₁ e.1)) (fun e => q₁ (h₁ e.1)) := by
        obtain ⟨f₀, hf₀bi, hf₀nz⟩ := hFullQ
        refine ⟨fun e => f₀ (eEQ.symm e), fun x => ?_, fun e => hf₀nz (eEQ.symm e)⟩
        rw [← hf₀bi x]
        refine (Fintype.sum_equiv eEQ _ _ ?_).symm
        intro e
        have heq_t : q₁ (t₁ (eEQ e).1) = q (t e.1) := hq₁p (t e.1)
        have heq_h : q₁ (h₁ (eEQ e).1) = q (h e.1) := hq₁p (h e.1)
        simp only [heq_t, heq_h, Equiv.symm_apply_apply]
      have hlt : Fintype.card V₁ < n := by
        rw [← hcard]
        exact card_option_compl_lt S₀ hS₀card2
      exact ih (Fintype.card V₁) hlt V₁ E₁ Q t₁ h₁ q₁ rfl hsurj₁ hfib₁ hFullQ₁

-- ============================================================================
-- PART 1A: Cubic ∧ CycConn 6 → KEC 3
-- ============================================================================

private lemma handshaking_cut {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) :
    ∑ v ∈ S, (((Finset.univ : Finset E).filter (fun e => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => h e = v)).card) =
    2 * ((Finset.univ : Finset E).filter (fun e => t e ∈ S ∧ h e ∈ S)).card +
      (Cut V E t h S).card := by
  have h1 : ∀ f : E → V, ∑ v ∈ S, ((Finset.univ : Finset E).filter (fun e => f e = v)).card =
      ∑ e : E, (if f e ∈ S then 1 else 0) := by
    intro f
    calc ∑ v ∈ S, ((Finset.univ : Finset E).filter (fun e => f e = v)).card
        = ∑ v ∈ S, ∑ e : E, (if f e = v then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
      _ = ∑ e : E, ∑ v ∈ S, (if f e = v then 1 else 0) := Finset.sum_comm
      _ = ∑ e : E, (if f e ∈ S then 1 else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hf : f e ∈ S
          · simp only [hf, ↓reduceIte]
            rw [Finset.sum_eq_single (f e)]
            · simp
            · intro v _ hne; simp [hne.symm]
            · intro hnot; exact False.elim (hnot hf)
          · simp only [hf, ↓reduceIte]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : f e ≠ v := fun heq => hf (heq ▸ hv)
            simp [hne]
  rw [Finset.sum_add_distrib, h1 t, h1 h, ← Finset.sum_add_distrib]
  rw [Finset.card_filter, Cut, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]

private lemma hasCycle_of_edges_ge_verts {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (S : Finset V) (hS : S.Nonempty)
    (hge : S.card ≤ ((Finset.univ : Finset E).filter (fun e => t e ∈ S ∧ h e ∈ S)).card) :
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g := by
  let ES : Finset E := (Finset.univ : Finset E).filter (fun e => t e ∈ S ∧ h e ∈ S)
  obtain ⟨v₀, hv₀⟩ := hS
  let S' : Finset V := S.erase v₀
  have hlt : S'.card < ES.card := by
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hv₀
    dsimp only [ES] at *
    omega
  let L : ({e : E // e ∈ ES} → ZMod 2) →ₗ[ZMod 2] ({v : V // v ∈ S'} → ZMod 2) :=
    { toFun := fun g v =>
        ∑ e : {e : E // e ∈ ES},
          ((if t e.1 = v.1 then g e else (0 : ZMod 2)) +
           (if h e.1 = v.1 then g e else (0 : ZMod 2)))
      map_add' := fun g₁ g₂ => by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      map_smul' := fun c g => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hle
    omega
  have hker : ∃ g₀ : {e : E // e ∈ ES} → ZMod 2, g₀ ≠ 0 ∧ L g₀ = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnotinj
    intro g₁ g₂ heq
    have hsub : L (g₁ - g₂) = 0 := by rw [map_sub, heq, sub_self]
    by_contra hne
    exact hnone (g₁ - g₂) (sub_ne_zero.mpr hne) hsub
  obtain ⟨g₀, hg₀nz, hLg₀⟩ := hker
  let g : E → ZMod 2 := fun e => if he : e ∈ ES then g₀ ⟨e, he⟩ else 0
  have hgnz : ∃ e : E, g e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg₀nz
    ext ⟨e, he⟩
    have := hall e
    simpa [g, he] using this
  have hgsupp : ∀ e : E, g e ≠ 0 → t e ∈ S ∧ h e ∈ S := by
    intro e hne
    by_cases he : e ∈ ES
    · exact (Finset.mem_filter.mp he).2
    · exact False.elim (hne (by simp [g, he]))
  have hsum_eq : ∀ v : V,
      (∑ e : E, ((if t e = v then g e else 0) + (if h e = v then g e else 0))) =
      (∑ e : {e : E // e ∈ ES},
        ((if t e.1 = v then g₀ e else 0) + (if h e.1 = v then g₀ e else 0))) := by
    intro v
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E => e ∈ ES)]
    have hrest : ∑ e ∈ Finset.univ.filter (fun e : E => e ∉ ES),
        ((if t e = v then g e else 0) + (if h e = v then g e else 0)) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hnot : e ∉ ES := (Finset.mem_filter.mp he).2
      simp [g, hnot]
    rw [hrest, add_zero]
    have hfilt : Finset.univ.filter (fun e : E => e ∈ ES) = ES := by
      ext e; simp
    rw [hfilt, ← Finset.sum_coe_sort ES]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [g, e.2]
  have hCirc : Circ2 V E t h g := by
    intro v
    rw [hsum_eq v]
    by_cases hvS : v ∈ S
    · by_cases hvv₀ : v = v₀
      · subst v
        have htotal : ∑ w ∈ S, ∑ e : {e : E // e ∈ ES},
            ((if t e.1 = w then g₀ e else (0 : ZMod 2)) +
             (if h e.1 = w then g₀ e else (0 : ZMod 2))) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun e _ => ?_
          have htS : t e.1 ∈ S := (Finset.mem_filter.mp e.2).2.1
          have hhS : h e.1 ∈ S := (Finset.mem_filter.mp e.2).2.2
          rw [Finset.sum_add_distrib]
          have hs1 : ∑ w ∈ S, (if t e.1 = w then g₀ e else (0 : ZMod 2)) = g₀ e := by
            rw [Finset.sum_eq_single (t e.1)]
            · simp
            · intro w _ hne; simp [hne.symm]
            · intro hnot; exact False.elim (hnot htS)
          have hs2 : ∑ w ∈ S, (if h e.1 = w then g₀ e else (0 : ZMod 2)) = g₀ e := by
            rw [Finset.sum_eq_single (h e.1)]
            · simp
            · intro w _ hne; simp [hne.symm]
            · intro hnot; exact False.elim (hnot hhS)
          rw [hs1, hs2]
          generalize g₀ e = c
          fin_cases c <;> decide
        rw [← Finset.add_sum_erase _ _ hv₀] at htotal
        have hS'zero : ∑ w ∈ S', ∑ e : {e : E // e ∈ ES},
            ((if t e.1 = w then g₀ e else (0 : ZMod 2)) +
             (if h e.1 = w then g₀ e else (0 : ZMod 2))) = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have := congrFun hLg₀ ⟨w, hw⟩
          simpa [L] using this
        change (∑ e : {e : E // e ∈ ES},
          ((if t e.1 = v₀ then g₀ e else (0 : ZMod 2)) +
           (if h e.1 = v₀ then g₀ e else (0 : ZMod 2)))) + _ = 0 at htotal
        rw [hS'zero, add_zero] at htotal
        exact htotal
      · have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hvv₀, hvS⟩
        have := congrFun hLg₀ ⟨v, hvS'⟩
        simpa [L] using this
    · refine Finset.sum_eq_zero fun e _ => ?_
      have htne : t e.1 ≠ v := fun heq => hvS (heq ▸ (Finset.mem_filter.mp e.2).2.1)
      have hhne : h e.1 ≠ v := fun heq => hvS (heq ▸ (Finset.mem_filter.mp e.2).2.2)
      simp [htne, hhne]
  exact ⟨g, hgnz, hgsupp, hCirc⟩

private lemma kec3_of_cubic_cycConn6 {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (t h : E → V)
    (hCub : ∀ v : V, ((Finset.univ : Finset E).filter (fun e => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e => h e = v)).card = 3)
    (hCyc : ∀ S : Finset V,
      (∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧
        (∀ e : E, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g) →
      (∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧
        (∀ e : E, g e ≠ 0 → t e ∈ (Finset.univ \ S) ∧ h e ∈ (Finset.univ \ S)) ∧
        Circ2 V E t h g) →
      6 ≤ (Cut V E t h S).card) :
    KEC V E 3 t h := by
  intro S hSne hScne
  by_contra hlt
  have hle2 : (Cut V E t h S).card ≤ 2 := by omega
  have hcycS : ∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧
      (∀ e : E, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g := by
    have hhs := handshaking_cut t h S
    have hsum : ∑ v ∈ S, (((Finset.univ : Finset E).filter (fun e => t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => h e = v)).card) = 3 * S.card := by
      rw [Finset.sum_congr rfl (fun v _ => hCub v), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum] at hhs
    have hpos : 1 ≤ S.card := hSne.card_pos
    exact hasCycle_of_edges_ge_verts t h S hSne (by omega)
  have hcutEq : Cut V E t h (Finset.univ \ S) = Cut V E t h S := by
    ext e
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
    tauto
  have hcycSc : ∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧
      (∀ e : E, g e ≠ 0 → t e ∈ (Finset.univ \ S) ∧ h e ∈ (Finset.univ \ S)) ∧
      Circ2 V E t h g := by
    have hhs := handshaking_cut t h (Finset.univ \ S)
    have hsum : ∑ v ∈ (Finset.univ \ S),
        (((Finset.univ : Finset E).filter (fun e => t e = v)).card +
         ((Finset.univ : Finset E).filter (fun e => h e = v)).card) =
        3 * (Finset.univ \ S).card := by
      rw [Finset.sum_congr rfl (fun v _ => hCub v), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum, hcutEq] at hhs
    have hpos : 1 ≤ (Finset.univ \ S).card := hScne.card_pos
    exact hasCycle_of_edges_ge_verts t h (Finset.univ \ S) hScne (by omega)
  have h6 := hCyc S hcycS hcycSc
  omega

-- ============================================================================
-- PART 1B: No IsCDTheta (loopless) ⇒ Simple ∧ GirthGe 5
-- ============================================================================

private lemma isCDTheta_of_two_cycle {V E : Type} [DecidableEq V] [DecidableEq E]
    (t h : E → V) (u v : V) (huv : u ≠ v) (e₁ e₂ : E) (he : e₁ ≠ e₂)
    (h1 : (t e₁ = u ∧ h e₁ = v) ∨ (h e₁ = u ∧ t e₁ = v))
    (h2 : (t e₂ = u ∧ h e₂ = v) ∨ (h e₂ = u ∧ t e₂ = v)) :
    ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      IsCDTheta {x : V // x ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) := by
  let S : Finset V := {u, v}
  let H : Finset E := {e₁, e₂}
  have hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he2
    · rcases h1 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
    · rcases Finset.mem_singleton.mp he2 with rfl
      rcases h2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
  refine ⟨S, H, hH, ?_⟩
  let u' : {x : V // x ∈ S} := ⟨u, by simp [S]⟩
  let v' : {x : V // x ∈ S} := ⟨v, by simp [S]⟩
  let e₁' : {e : E // e ∈ H} := ⟨e₁, by simp [H]⟩
  let e₂' : {e : E // e ∈ H} := ⟨e₂, by simp [H]⟩
  let a : Fin 2 → ℕ := ![1, 1]
  let pe : ∀ i : Fin 2, Fin (a i) → {e : E // e ∈ H} := fun i _ =>
    if i = 0 then e₁' else e₂'
  let pv : ∀ i : Fin 2, Fin (a i + 1) → {x : V // x ∈ S} := fun _ r =>
    if r.val = 0 then u' else v'
  refine ⟨u', v', 2, a, pe, pv, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; exact huv (congrArg Subtype.val hEq)
  · intro i; fin_cases i <;> decide
  · decide
  · intro i; fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro i r
    fin_cases i
    · fin_cases r
      rcases h1 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
    · fin_cases r
      rcases h2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
  · intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact False.elim (he (congrArg Subtype.val heq))
    · exact False.elim (he (congrArg Subtype.val heq).symm)
    · rfl
  · intro i r h0 hlt
    fin_cases i <;> (dsimp [a] at hlt; omega)
  · intro i₁ i₂ r₁ r₂ h01 hlt1 _ _ _
    fin_cases i₁ <;> (dsimp [a] at hlt1; omega)
  · intro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxv
    · exact ⟨0, ⟨0, by decide⟩, rfl⟩
    · rcases Finset.mem_singleton.mp hxv with rfl
      exact ⟨0, ⟨1, by decide⟩, rfl⟩

private lemma isCDTheta_of_three_cycle {V E : Type} [DecidableEq V] [DecidableEq E]
    (t h : E → V) (u w v : V) (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v)
    (e₁ e₂ e₃ : E) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he1 : (t e₁ = u ∧ h e₁ = v) ∨ (h e₁ = u ∧ t e₁ = v))
    (he2 : (t e₂ = u ∧ h e₂ = w) ∨ (h e₂ = u ∧ t e₂ = w))
    (he3 : (t e₃ = w ∧ h e₃ = v) ∨ (h e₃ = w ∧ t e₃ = v)) :
    ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      IsCDTheta {x : V // x ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) := by
  let S : Finset V := {u, w, v}
  let H : Finset E := {e₁, e₂, e₃}
  have hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rcases he1 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · rcases he2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
      · rcases Finset.mem_singleton.mp he'' with rfl
        rcases he3 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
  refine ⟨S, H, hH, ?_⟩
  let u' : {x : V // x ∈ S} := ⟨u, by simp [S]⟩
  let w' : {x : V // x ∈ S} := ⟨w, by simp [S]⟩
  let v' : {x : V // x ∈ S} := ⟨v, by simp [S]⟩
  let e₁' : {e : E // e ∈ H} := ⟨e₁, by simp [H]⟩
  let e₂' : {e : E // e ∈ H} := ⟨e₂, by simp [H]⟩
  let e₃' : {e : E // e ∈ H} := ⟨e₃, by simp [H]⟩
  let a : Fin 2 → ℕ := ![1, 2]
  let pe : ∀ i : Fin 2, Fin (a i) → {e : E // e ∈ H} := fun i r =>
    if i = 0 then e₁' else if r.val = 0 then e₂' else e₃'
  let pv : ∀ i : Fin 2, Fin (a i + 1) → {x : V // x ∈ S} := fun i r =>
    if i = 0 then (if r.val = 0 then u' else v')
    else (if r.val = 0 then u' else if r.val = 1 then w' else v')
  refine ⟨u', v', 2, a, pe, pv, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; exact huv (congrArg Subtype.val hEq)
  · intro i; fin_cases i <;> decide
  · decide
  · intro i; fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro i r
    fin_cases i
    · fin_cases r
      rcases he1 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
    · fin_cases r
      · rcases he2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
        · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
      · rcases he3 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
        · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
  · intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact False.elim (h12 (congrArg Subtype.val heq))
    · exact False.elim (h13 (congrArg Subtype.val heq))
    · exact False.elim (h12 (congrArg Subtype.val heq).symm)
    · exact False.elim (h13 (congrArg Subtype.val heq).symm)
    · rfl
    · exact False.elim (h23 (congrArg Subtype.val heq))
    · exact False.elim (h23 (congrArg Subtype.val heq).symm)
    · rfl
  · intro i r h0 hlt
    fin_cases i <;> fin_cases r
    · simp at h0
    · simp [a] at hlt
    · simp at h0
    · exact ⟨fun hEq => huw (congrArg Subtype.val hEq).symm,
             fun hEq => hwv (congrArg Subtype.val hEq)⟩
    · simp [a] at hlt
  · intro i₁ i₂ r₁ r₂ h01 hlt1 h02 hlt2 _
    fin_cases i₁
    · dsimp [a] at hlt1; omega
    · fin_cases i₂
      · dsimp [a] at hlt2; omega
      · dsimp [a] at hlt1 hlt2; exact ⟨rfl, by omega⟩
  · intro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨0, ⟨0, by decide⟩, rfl⟩
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact ⟨1, ⟨1, by decide⟩, rfl⟩
      · rcases Finset.mem_singleton.mp hx'' with rfl
        exact ⟨0, ⟨1, by decide⟩, rfl⟩

private lemma isCDTheta_of_four_cycle {V E : Type} [DecidableEq V] [DecidableEq E]
    (t h : E → V) (u w₁ v w₂ : V)
    (huw1 : u ≠ w₁) (huv : u ≠ v) (huw2 : u ≠ w₂)
    (hw1v : w₁ ≠ v) (hw12 : w₁ ≠ w₂) (hw2v : w₂ ≠ v)
    (e₁ e₂ e₃ e₄ : E)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (he1 : (t e₁ = u ∧ h e₁ = w₁) ∨ (h e₁ = u ∧ t e₁ = w₁))
    (he2 : (t e₂ = w₁ ∧ h e₂ = v) ∨ (h e₂ = w₁ ∧ t e₂ = v))
    (he3 : (t e₃ = w₂ ∧ h e₃ = v) ∨ (h e₃ = w₂ ∧ t e₃ = v))
    (he4 : (t e₄ = u ∧ h e₄ = w₂) ∨ (h e₄ = u ∧ t e₄ = w₂)) :
    ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      IsCDTheta {x : V // x ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) := by
  let S : Finset V := {u, w₁, v, w₂}
  let H : Finset E := {e₁, e₂, e₃, e₄}
  have hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · rcases he1 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · rcases he2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
      · rcases Finset.mem_insert.mp he'' with rfl | he'''
        · rcases he3 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
        · rcases Finset.mem_singleton.mp he''' with rfl
          rcases he4 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [S, ht, hh]
  refine ⟨S, H, hH, ?_⟩
  let u' : {x : V // x ∈ S} := ⟨u, by simp [S]⟩
  let w₁' : {x : V // x ∈ S} := ⟨w₁, by simp [S]⟩
  let v' : {x : V // x ∈ S} := ⟨v, by simp [S]⟩
  let w₂' : {x : V // x ∈ S} := ⟨w₂, by simp [S]⟩
  let e₁' : {e : E // e ∈ H} := ⟨e₁, by simp [H]⟩
  let e₂' : {e : E // e ∈ H} := ⟨e₂, by simp [H]⟩
  let e₃' : {e : E // e ∈ H} := ⟨e₃, by simp [H]⟩
  let e₄' : {e : E // e ∈ H} := ⟨e₄, by simp [H]⟩
  let a : Fin 2 → ℕ := ![2, 2]
  let pe : ∀ i : Fin 2, Fin (a i) → {e : E // e ∈ H} := fun i r =>
    if i = 0 then (if r.val = 0 then e₁' else e₂')
    else (if r.val = 0 then e₄' else e₃')
  let pv : ∀ i : Fin 2, Fin (a i + 1) → {x : V // x ∈ S} := fun i r =>
    if i = 0 then (if r.val = 0 then u' else if r.val = 1 then w₁' else v')
    else (if r.val = 0 then u' else if r.val = 1 then w₂' else v')
  refine ⟨u', v', 2, a, pe, pv, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; exact huv (congrArg Subtype.val hEq)
  · intro i; fin_cases i <;> decide
  · decide
  · intro i; fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro i r
    fin_cases i <;> fin_cases r
    · rcases he1 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
    · rcases he2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
    · rcases he4 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
    · rcases he3 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · left; exact ⟨Subtype.ext ht, Subtype.ext hh⟩
      · right; exact ⟨Subtype.ext hh, Subtype.ext ht⟩
  · intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact False.elim (h12 (congrArg Subtype.val heq))
    · exact False.elim (h12 (congrArg Subtype.val heq).symm)
    · rfl
    · exact False.elim (h14 (congrArg Subtype.val heq))
    · exact False.elim (h13 (congrArg Subtype.val heq))
    · exact False.elim (h24 (congrArg Subtype.val heq))
    · exact False.elim (h23 (congrArg Subtype.val heq))
    · exact False.elim (h14 (congrArg Subtype.val heq).symm)
    · exact False.elim (h24 (congrArg Subtype.val heq).symm)
    · exact False.elim (h13 (congrArg Subtype.val heq).symm)
    · exact False.elim (h23 (congrArg Subtype.val heq).symm)
    · rfl
    · exact False.elim (h34 (congrArg Subtype.val heq).symm)
    · exact False.elim (h34 (congrArg Subtype.val heq))
    · rfl
  · intro i r h0 hlt
    fin_cases i <;> fin_cases r
    · simp at h0
    · exact ⟨fun hEq => huw1 (congrArg Subtype.val hEq).symm,
             fun hEq => hw1v (congrArg Subtype.val hEq)⟩
    · simp [a] at hlt
    · simp at h0
    · exact ⟨fun hEq => huw2 (congrArg Subtype.val hEq).symm,
             fun hEq => hw2v (congrArg Subtype.val hEq)⟩
    · simp [a] at hlt
  · intro i₁ i₂ r₁ r₂ h01 hlt1 h02 hlt2 hEq
    fin_cases i₁ <;> fin_cases i₂
    · dsimp [a] at hlt1 hlt2; exact ⟨rfl, by omega⟩
    · fin_cases r₁ <;> fin_cases r₂
      · simp at h01
      · simp at h01
      · simp at h01
      · simp at h02
      · exact False.elim (hw12 (congrArg Subtype.val hEq))
      · simp [a] at hlt2
      · simp [a] at hlt1
      · simp [a] at hlt1
      · simp [a] at hlt1
    · fin_cases r₁ <;> fin_cases r₂
      · simp at h01
      · simp at h01
      · simp at h01
      · simp at h02
      · exact False.elim (hw12 (congrArg Subtype.val hEq).symm)
      · simp [a] at hlt2
      · simp [a] at hlt1
      · simp [a] at hlt1
      · simp [a] at hlt1
    · dsimp [a] at hlt1 hlt2; exact ⟨rfl, by omega⟩
  · intro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨0, ⟨0, by decide⟩, rfl⟩
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact ⟨0, ⟨1, by decide⟩, rfl⟩
      · rcases Finset.mem_insert.mp hx'' with rfl | hx'''
        · exact ⟨0, ⟨2, by decide⟩, rfl⟩
        · rcases Finset.mem_singleton.mp hx''' with rfl
          exact ⟨1, ⟨1, by decide⟩, rfl⟩

private lemma circ2_other_edge {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (hNL : ∀ e : E, t e ≠ h e)
    (g : E → ZMod 2) (hC : Circ2 V E t h g)
    (e : E) (hge : g e ≠ 0) (x : V) (hx : t e = x ∨ h e = x) :
    ∃ e' : E, e' ≠ e ∧ g e' ≠ 0 ∧ (t e' = x ∨ h e' = x) := by
  by_contra hnone
  push Not at hnone
  have hsum := hC x
  have hterm : (if t e = x then g e else (0 : ZMod 2)) +
      (if h e = x then g e else (0 : ZMod 2)) = g e := by
    rcases hx with ht | hh
    · have hne : h e ≠ x := fun hh => hNL e (ht.trans hh.symm)
      simp [ht, hne]
    · have hne : t e ≠ x := fun ht => hNL e (ht.trans hh.symm)
      simp [hh, hne]
  have hsing : ∑ e' : E, ((if t e' = x then g e' else (0 : ZMod 2)) +
      (if h e' = x then g e' else (0 : ZMod 2))) = g e := by
    rw [Finset.sum_eq_single e]
    · exact hterm
    · intro e' _ hne
      by_cases hge' : g e' = 0
      · simp [hge']
      · have hnot := hnone e' hne hge'
        simp [hnot.1, hnot.2]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ e))
  rw [hsing] at hsum
  exact hge hsum

private lemma simple_of_no_isCDTheta {V E : Type} [DecidableEq V] [DecidableEq E]
    (t h : E → V) (hNL : ∀ e : E, t e ≠ h e)
    (hNoTh : ¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      IsCDTheta {x : V // x ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) :
    ∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂ := by
  intro e₁ e₂ hsame
  by_contra hne
  apply hNoTh
  refine isCDTheta_of_two_cycle t h (t e₁) (h e₁) (hNL e₁) e₁ e₂ hne (Or.inl ⟨rfl, rfl⟩) ?_
  rcases hsame with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact Or.inl ⟨ht.symm, hh.symm⟩
  · exact Or.inr ⟨ht.symm, hh.symm⟩

private lemma girthGe5_of_no_isCDTheta {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (hNL : ∀ e : E, t e ≠ h e)
    (hNoTh : ¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      IsCDTheta {x : V // x ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) :
    GirthGe V E 5 t h := by
  have hSimp := simple_of_no_isCDTheta t h hNL hNoTh
  intro g hC ⟨e₁, hge₁⟩
  by_contra hlt5
  let F : Finset E := (Finset.univ : Finset E).filter (fun e => g e ≠ 0)
  have hFle4 : F.card ≤ 4 := by dsimp only [F]; omega
  let u := t e₁
  let w₁ := h e₁
  have huw1 : u ≠ w₁ := hNL e₁
  obtain ⟨e₂, h21, hge₂, he2w1⟩ := circ2_other_edge t h hNL g hC e₁ hge₁ w₁ (Or.inr rfl)
  let v := if t e₂ = w₁ then h e₂ else t e₂
  have he2 : (t e₂ = w₁ ∧ h e₂ = v) ∨ (h e₂ = w₁ ∧ t e₂ = v) := by
    rcases he2w1 with ht | hh
    · left; exact ⟨ht, by simp [v, ht]⟩
    · right
      have hne : t e₂ ≠ w₁ := fun ht => hNL e₂ (ht.trans hh.symm)
      exact ⟨hh, by simp [v, hne]⟩
  have hw1v : w₁ ≠ v := by
    rcases he2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · rw [← ht, ← hh]; exact hNL e₂
    · rw [← hh, ← ht]; exact (hNL e₂).symm
  have huv : u ≠ v := by
    intro hEq
    apply h21
    apply hSimp e₂ e₁
    rcases he2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · exact Or.inr ⟨ht, hh.trans hEq.symm⟩
    · exact Or.inl ⟨ht.trans hEq.symm, hh⟩
  obtain ⟨e₃, h32, hge₃, he3v⟩ := circ2_other_edge t h hNL g hC e₂ hge₂ v
    (by rcases he2 with ⟨_, hh⟩ | ⟨_, ht⟩; exact Or.inr hh; exact Or.inl ht)
  let w₂ := if t e₃ = v then h e₃ else t e₃
  have he3 : (t e₃ = w₂ ∧ h e₃ = v) ∨ (h e₃ = w₂ ∧ t e₃ = v) := by
    rcases he3v with ht | hh
    · right; exact ⟨by simp [w₂, ht], ht⟩
    · left
      have hne : t e₃ ≠ v := fun ht => hNL e₃ (ht.trans hh.symm)
      exact ⟨by simp [w₂, hne], hh⟩
  have hw2v : w₂ ≠ v := by
    rcases he3 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · rw [← ht, ← hh]; exact hNL e₃
    · rw [← hh, ← ht]; exact (hNL e₃).symm
  have hw12 : w₁ ≠ w₂ := by
    intro hEq
    apply h32
    apply hSimp e₃ e₂
    rcases he3 with ⟨ht3, hh3⟩ | ⟨hh3, ht3⟩ <;> rcases he2 with ⟨ht2, hh2⟩ | ⟨hh2, ht2⟩
    · exact Or.inl ⟨ht3.trans (hEq.symm.trans ht2.symm), hh3.trans hh2.symm⟩
    · exact Or.inr ⟨ht3.trans (hEq.symm.trans hh2.symm), hh3.trans ht2.symm⟩
    · exact Or.inr ⟨ht3.trans hh2.symm, hh3.trans (hEq.symm.trans ht2.symm)⟩
    · exact Or.inl ⟨ht3.trans ht2.symm, hh3.trans (hEq.symm.trans hh2.symm)⟩
  have h31 : e₃ ≠ e₁ := by
    rintro rfl
    rcases he3v with ht | hh
    · exact huv ht
    · exact hw1v hh
  by_cases huw2 : u = w₂
  · apply hNoTh
    exact isCDTheta_of_three_cycle t h u w₁ v huw1 huv hw1v e₃ e₁ e₂ h31 h32 h21.symm
      (by rwa [← huw2] at he3) (Or.inl ⟨rfl, rfl⟩) he2
  · obtain ⟨e₄, h41, hge₄, he4u⟩ := circ2_other_edge t h hNL g hC e₁ hge₁ u (Or.inl rfl)
    have h42 : e₄ ≠ e₂ := by
      rintro rfl
      rcases he4u with ht | hh <;> rcases he2 with ⟨ht2, hh2⟩ | ⟨hh2, ht2⟩
      · exact huw1 (ht.symm.trans ht2)
      · exact huv (ht.symm.trans ht2)
      · exact huv (hh.symm.trans hh2)
      · exact huw1 (hh.symm.trans hh2)
    have h43 : e₄ ≠ e₃ := by
      rintro rfl
      rcases he4u with ht | hh <;> rcases he3 with ⟨ht3, hh3⟩ | ⟨hh3, ht3⟩
      · exact huw2 (ht.symm.trans ht3)
      · exact huv (ht.symm.trans ht3)
      · exact huv (hh.symm.trans hh3)
      · exact huw2 (hh.symm.trans hh3)
    have hsub : ({e₁, e₂, e₃, e₄} : Finset E) ⊆ F := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge₁⟩
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge₂⟩
        · rcases Finset.mem_insert.mp he'' with rfl | he'''
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge₃⟩
          · rcases Finset.mem_singleton.mp he''' with rfl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge₄⟩
    have hcard4 : ({e₁, e₂, e₃, e₄} : Finset E).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h43.symm]
      · simp [h32.symm, h42.symm]
      · simp [h21.symm, h31.symm, h41.symm]
    have hFeq : F = {e₁, e₂, e₃, e₄} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨e₅, h53, hge₅, he5w2⟩ := circ2_other_edge t h hNL g hC e₃ hge₃ w₂
      (by rcases he3 with ⟨ht, _⟩ | ⟨hh, _⟩; exact Or.inl ht; exact Or.inr hh)
    have he5F : e₅ ∈ ({e₁, e₂, e₃, e₄} : Finset E) := by
      rw [← hFeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge₅⟩
    have h51 : e₅ ≠ e₁ := by
      rintro rfl
      rcases he5w2 with ht | hh
      · exact huw2 ht
      · exact hw12 hh
    have h52 : e₅ ≠ e₂ := by
      rintro rfl
      rcases he5w2 with ht | hh <;> rcases he2 with ⟨ht2, hh2⟩ | ⟨hh2, ht2⟩
      · exact hw12 (ht2.symm.trans ht)
      · exact hw2v (ht.symm.trans ht2)
      · exact hw2v (hh.symm.trans hh2)
      · exact hw12 (hh2.symm.trans hh)
    have h5eq4 : e₅ = e₄ := by
      rcases Finset.mem_insert.mp he5F with h | he'
      · exact False.elim (h51 h)
      · rcases Finset.mem_insert.mp he' with h | he''
        · exact False.elim (h52 h)
        · rcases Finset.mem_insert.mp he'' with h | he'''
          · exact False.elim (h53 h)
          · exact Finset.mem_singleton.mp he'''
    rw [h5eq4] at he5w2
    have he4 : (t e₄ = u ∧ h e₄ = w₂) ∨ (h e₄ = u ∧ t e₄ = w₂) := by
      rcases he4u with ht | hh <;> rcases he5w2 with ht2 | hh2
      · exact False.elim (huw2 (ht.symm.trans ht2))
      · exact Or.inl ⟨ht, hh2⟩
      · exact Or.inr ⟨hh, ht2⟩
      · exact False.elim (huw2 (hh.symm.trans hh2))
    apply hNoTh
    exact isCDTheta_of_four_cycle t h u w₁ v w₂ huw1 huv huw2 hw1v hw12 hw2v
      e₁ e₂ e₃ e₄ h21.symm h31.symm h41.symm h32.symm h42.symm h43.symm
      (Or.inl ⟨rfl, rfl⟩) he2 he3 he4

-- ============================================================================
-- PART 1C: Strong Contraction Descent (KEC 3 → Z5Conn assuming Core)
-- ============================================================================

private lemma kec_loopless {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (r : ℕ) (t h : E → V) (hk : KEC V E r t h) :
    KEC V {e : E // t e ≠ h e} r (fun e => t e.1) (fun e => h e.1) := by
  intro S hSne hScne
  have hsub : Cut V E t h S ⊆
      (Cut V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1) S).image Subtype.val := by
    intro e he
    have hnot : ¬ (t e ∈ S ↔ h e ∈ S) := (Finset.mem_filter.mp he).2
    have hne : t e ≠ h e := fun heq => hnot (by rw [heq])
    exact Finset.mem_image.mpr ⟨⟨e, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
  exact (hk S hSne hScne).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

private lemma kec_contraction {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (r : ℕ) (t h : E → V) (S : Finset V) (hS : S.Nonempty)
    (hk : KEC V E r t h) :
    let Q : Type := Option {v : V // v ∉ S}
    let q : V → Q := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
    let E' : Type := {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
    KEC Q E' r (fun e => q (t e.1)) (fun e => q (h e.1)) := by
  intro Q q E' T hTne hTcne
  let U : Finset V := Finset.univ.filter (fun v : V => q v ∈ T)
  have hqsurj : Function.Surjective q := by
    intro u
    cases u with
    | none =>
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, by simp [q, hs]⟩
    | some v => exact ⟨v.1, by simp [q, v.2]⟩
  have hUne : U.Nonempty := by
    obtain ⟨u, hu⟩ := hTne
    obtain ⟨v, rfl⟩ := hqsurj u
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hUcne : (Finset.univ \ U).Nonempty := by
    obtain ⟨u, hu⟩ := hTcne
    obtain ⟨v, rfl⟩ := hqsurj u
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hvU
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mp hvU).2
  have hsub : Cut V E t h U ⊆
      (Cut Q E' (fun e => q (t e.1)) (fun e => q (h e.1)) T).image Subtype.val := by
    intro e he
    have hnot : ¬ (t e ∈ U ↔ h e ∈ U) := (Finset.mem_filter.mp he).2
    have hnotQ : ¬ (q (t e) ∈ T ↔ q (h e) ∈ T) := by
      simpa [U, Finset.mem_filter] using hnot
    have hneS : ¬ (t e ∈ S ∧ h e ∈ S) := by
      rintro ⟨htS, hhS⟩
      apply hnotQ
      simp [q, htS, hhS]
    exact Finset.mem_image.mpr ⟨⟨e, hneS⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotQ⟩, rfl⟩
  exact (hk U hUne hUcne).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

private lemma kec3_imp_z5conn
    (hCore : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      2 ≤ Fintype.card V →
      (∀ e : E, t e ≠ h e) →
      (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
      KEC V E 3 t h →
      GirthGe V E 5 t h →
      (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
        IsCDTheta {v : V // v ∈ S} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
      (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
        2 ≤ S.card ∧
        KEC {v : V // v ∈ S} {e : E // e ∈ H} 3
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
        PlMap {v : V // v ∈ S} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
      Z5Conn V E t h) :
    ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Fintype.card V = n → KEC V E 3 t h → Z5Conn V E t h := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ _ _ t h hcard h3
    by_cases hle1 : Fintype.card V ≤ 1
    · exact z5conn_of_card_le_one t h hle1
    · have h2 : 2 ≤ Fintype.card V := by omega
      rw [(loop_equiv t h).1]
      let E₀ : Type := {e : E // t e ≠ h e}
      let t₀ : E₀ → V := fun e => t e.1
      let h₀ : E₀ → V := fun e => h e.1
      have hNL : ∀ e : E₀, t₀ e ≠ h₀ e := fun e => e.2
      have h3₀ : KEC V E₀ 3 t₀ h₀ := kec_loopless 3 t h h3
      by_cases hRed : ∃ (S : Finset V) (H : Finset E₀) (hH : ∀ e ∈ H, t₀ e ∈ S ∧ h₀ e ∈ S),
          2 ≤ S.card ∧
          Z5Conn {v : V // v ∈ S} {e : E₀ // e ∈ H}
            (fun e => ⟨t₀ e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h₀ e.1, (hH e.1 e.2).2⟩)
      · obtain ⟨S, H, hH, hS2, hZS⟩ := hRed
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        rw [(contract_equiv t₀ h₀ S H hSne hH hZS).1]
        have hlt : Fintype.card (Option {v : V // v ∉ S}) < n := by
          rw [← hcard]; exact card_option_compl_lt S hS2
        exact ih _ hlt _ _ _ _ rfl (kec_contraction 3 t₀ h₀ S hSne h3₀)
      · have hNoTh : ¬ ∃ (S : Finset V) (H : Finset E₀) (hH : ∀ e ∈ H, t₀ e ∈ S ∧ h₀ e ∈ S),
            IsCDTheta {v : V // v ∈ S} {e : E₀ // e ∈ H}
              (fun e => ⟨t₀ e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h₀ e.1, (hH e.1 e.2).2⟩) := by
          rintro ⟨S, H, hH, hTh⟩
          have ⟨u, v, _, _, _, _, huv, _⟩ := hTh
          have hS2 : 2 ≤ S.card := by
            have hlt1 : 1 < Fintype.card {x : V // x ∈ S} :=
              Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
            rw [Fintype.card_coe] at hlt1
            omega
          exact hRed ⟨S, H, hH, hS2, z5conn_of_isCDTheta _ _ hTh⟩
        have hNoPl : ¬ ∃ (S : Finset V) (H : Finset E₀) (hH : ∀ e ∈ H, t₀ e ∈ S ∧ h₀ e ∈ S),
            2 ≤ S.card ∧
            KEC {v : V // v ∈ S} {e : E₀ // e ∈ H} 3
              (fun e => ⟨t₀ e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h₀ e.1, (hH e.1 e.2).2⟩) ∧
            PlMap {v : V // v ∈ S} {e : E₀ // e ∈ H}
              (fun e => ⟨t₀ e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h₀ e.1, (hH e.1 e.2).2⟩) := by
          rintro ⟨S, H, hH, hS2, hK3S, hPlS⟩
          exact hRed ⟨S, H, hH, hS2, z5conn_of_planar3EC _ _ hK3S hPlS⟩
        have hSimp := simple_of_no_isCDTheta t₀ h₀ hNL hNoTh
        have hGirth := girthGe5_of_no_isCDTheta t₀ h₀ hNL hNoTh
        exact hCore V E₀ t₀ h₀ h2 hNL hSimp h3₀ hGirth hNoTh hNoPl

end FiveFlowParentBridge

theorem Conjectures.FiveFlow.Z5ConnectivityParentBridge : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
      ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let KEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → r ≤ (Cut V E t h S).card
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let IsCDTheta (V E : Type) (t h : E → V) : Prop :=
    ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
      (pe : ∀ i : Fin k, Fin (a i) → E)
      (pv : ∀ i : Fin k, Fin (a i + 1) → V),
      u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
      (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
      (∀ (i : Fin k) (r : Fin (a i)),
        (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
        (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
      Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
      (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
      (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
        0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
        pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
      (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)
  let PlMap (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
    let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
    let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
    ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
      (∀ d : E × Bool, ep (σ d) = ep d) ∧
      (∀ v : V, ∃ d : E × Bool, ep d = v) ∧
      (∀ d₁ d₂ : E × Bool, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
      (∀ d₁ d₂ : E × Bool, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
      Function.Surjective face ∧
      (∀ d₁ d₂ : E × Bool, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact
    ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        2 ≤ Fintype.card V →
        (∀ e : E, t e ≠ h e) →
        (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
        KEC V E 3 t h →
        GirthGe V E 5 t h →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          IsCDTheta {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card ∧
          KEC {v : V // v ∈ S} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
          PlMap {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        Z5Conn V E t h) →
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r) ∧
    (∀ (V E Q : Type) [Fintype V] [Fintype E] [Fintype Q] [DecidableEq V] [DecidableEq E]
      [DecidableEq Q] (t h : E → V) (q : V → Q),
      Function.Surjective q →
      (∀ x : Q,
        let Sx : Finset V := Finset.univ.filter (fun v : V => q v = x)
        Sx.card = 1 ∨
        ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
          IsCDTheta {v : V // v ∈ Sx} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∨
          (KEC {v : V // v ∈ Sx} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
           PlMap {v : V // v ∈ Sx} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩))) →
      KEC Q {e : E // q (t e) ≠ q (h e)} 4 (fun e => q (t e.1)) (fun e => q (h e.1)) →
      ∃ r : E → ℤ, IntGood V E t h r)) := by
  dsimp only
  constructor
  · intro hCore
    have hCore' : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (t h : E → V),
        2 ≤ Fintype.card V →
        (∀ e : E, t e ≠ h e) →
        (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
        FiveFlowParentBridge.KEC V E 3 t h →
        FiveFlowParentBridge.GirthGe V E 5 t h →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          FiveFlowParentBridge.IsCDTheta {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card ∧
          FiveFlowParentBridge.KEC {v : V // v ∈ S} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
          FiveFlowParentBridge.PlMap {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        FiveFlowParentBridge.Z5Conn V E t h := by
      intro V E _ _ _ _ t h h2 hNL hSimp h3 hG hNoTh hNoPl
      have hRes := hCore V E t h h2 hNL hSimp
        (fun S h1 h2' => by convert h3 S h1 h2')
        (fun g hC hne => by convert hG g (fun v => by convert hC v) hne)
        (fun ⟨S, H, hH, hTh⟩ => hNoTh ⟨S, H, hH, hTh⟩)
        (fun ⟨S, H, hH, hS2, hK3, hPl⟩ =>
          hNoPl ⟨S, H, hH, hS2, fun T hT1 hT2 => by convert hK3 T hT1 hT2, hPl⟩)
      intro β hβ
      obtain ⟨f, hfnz, hfbi⟩ := hRes β hβ
      exact ⟨f, hfnz, fun v => by convert hfbi v⟩
    have hEnd := Conjectures.FiveFlow.CyclicSixCubicEndpoint
    dsimp only at hEnd
    refine hEnd ?_
    intro V E _ _ _ _ t h _hCl hCub hCyc _hG6
    have hCub' : ∀ v : V, ((Finset.univ : Finset E).filter (fun e => t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e => h e = v)).card = 3 := by
      intro v; convert hCub v
    have hCyc' : ∀ S : Finset V,
        (∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧
          (∀ e : E, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) ∧ FiveFlowParentBridge.Circ2 V E t h g) →
        (∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧
          (∀ e : E, g e ≠ 0 → t e ∈ (Finset.univ \ S) ∧ h e ∈ (Finset.univ \ S)) ∧
          FiveFlowParentBridge.Circ2 V E t h g) →
        6 ≤ (FiveFlowParentBridge.Cut V E t h S).card := by
      intro S hS1 hS2
      convert hCyc S
        (by rcases hS1 with ⟨g, h1, h2, h3⟩; exact ⟨g, h1, h2, fun v => by convert h3 v⟩)
        (by rcases hS2 with ⟨g, h1, h2, h3⟩; exact ⟨g, h1, h2, fun v => by convert h3 v⟩)
    have h3 : FiveFlowParentBridge.KEC V E 3 t h :=
      FiveFlowParentBridge.kec3_of_cubic_cycConn6 t h hCub' hCyc'
    have hZ : FiveFlowParentBridge.Z5Conn V E t h :=
      FiveFlowParentBridge.kec3_imp_z5conn hCore' (Fintype.card V) V E t h rfl h3
    obtain ⟨f, hfbi, hfnz⟩ := FiveFlowParentBridge.z5conn_imp_full t h hZ
    exact ⟨f, fun v => by convert hfbi v, hfnz⟩
  · intro V E Q _ _ _ _ _ _ t h q hsurj hfib h4
    let E' : Type := {e : E // q (t e) ≠ q (h e)}
    let t' : E' → Q := fun e => q (t e.1)
    let h' : E' → Q := fun e => q (h e.1)
    have h4' : FiveFlowParentBridge.KEC Q E' 4 t' h' := by
      intro S hSne hScne
      convert h4 S hSne hScne
    have hFullQ : FiveFlowParentBridge.Full Q E' t' h' :=
      FiveFlowParentBridge.full_of_fourEC t' h' h4'
    have hfibZ : ∀ x : Q,
        let Sx : Finset V := Finset.univ.filter (fun v : V => q v = x)
        Sx.card = 1 ∨
        ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
          FiveFlowParentBridge.Z5Conn {v : V // v ∈ Sx} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) := by
      intro x
      dsimp only
      rcases hfib x with h1 | ⟨H, hH, hTh | ⟨hK3, hPl⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨H, hH, FiveFlowParentBridge.z5conn_of_isCDTheta _ _ hTh⟩
      · exact Or.inr ⟨H, hH, FiveFlowParentBridge.z5conn_of_planar3EC _ _
          (fun T hT1 hT2 => by convert hK3 T hT1 hT2) hPl⟩
    have hFull : FiveFlowParentBridge.Full V E t h :=
      FiveFlowParentBridge.full_of_z5conn_fibers (Fintype.card V) V E Q t h q rfl
        hsurj hfibZ hFullQ
    obtain ⟨r, hr1, hr2⟩ := (FiveFlowParentBridge.full_iff_intGood t h).mpr hFull
    exact ⟨r, hr1, fun v => by convert hr2 v⟩
