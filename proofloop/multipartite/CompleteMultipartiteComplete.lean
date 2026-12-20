import Conjectures.AntimagicGraphs.HighMaxDegreeYilma

-- Complete multipartite graphs, after Alon, Kaplan, Lev, Roditty and Yuster (2004).
-- We use the verified high-degree theorem of the Hub19 development together
-- with its rank and numbering lemmas. We adapt its edge labelling argument.
-- For the bipartite part we resolve an isolated collision by a single swap.
-- With internal edges a deficit in the largest possible subtotal suffices.
open SimpleGraph Finset Classical Hub19
namespace GridProof
noncomputable section
def row (s : ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) := ∑ j ∈ range s, f i j
def col (r : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) := ∑ i ∈ range r, f i j

def Good (r s : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < r, ∀ j < s, 1 ≤ f i j ∧ f i j ≤ r*s) ∧
  (∀ i < r, ∀ j < s, ∀ k < r, ∀ l < s, f i j = f k l → i = k ∧ j = l) ∧
  (∀ i < r, ∀ k < r, i < k → row s f i < row s f k) ∧
  (∀ j < s, ∀ l < s, j < l → col r f j < col r f l)

def cells (r i j : ℕ) := i + 1 + r*j

theorem base (r s : ℕ) (hr : 4 ≤ r) (hs : 4 ≤ s) : Good r s (cells r) := by
  have mono (j l i k : ℕ) (hi : i < r) (hj : j < l) : cells r i j < cells r k l := by
    unfold cells
    have := Nat.mul_le_mul_left r (show j+1 ≤ l from hj)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j hj
    have := mono j s i 0 hi hj
    unfold cells at *
    omega
  · intro i hi j hj k hk l hl e
    rcases lt_trichotomy j l with h|h|h
    · exact False.elim ((mono j l i k hi h).ne e)
    · subst l
      exact ⟨by simpa [cells] using e,rfl⟩
    · exact False.elim ((mono l j k i hk h).ne e.symm)
  · intro i hi k hk h
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega : s ≠ 0))
    intro j _
    unfold cells
    omega
  · intro j hj l hl h
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega : r ≠ 0))
    exact fun i hi => mono j l i i (mem_range.mp hi) h

theorem row_formula (r s i : ℕ) :
    row s (cells r) i = s*(i+1) + r*(∑ j ∈ range s, j) := by
  simp [row,cells,sum_add_distrib,mul_add]
  exact (Finset.mul_sum _ _ _).symm

theorem col_formula (r j : ℕ) :
    col r (cells r) j = (∑ i ∈ range r, i) + r + r*r*j := by
  simp [col,cells,sum_add_distrib,mul_assoc]

def shift (r : ℕ) (p : ℕ → ℕ) (i j : ℕ) :=
  if j = 0 then p i + 1 else cells r i j

theorem shiftRow (r s : ℕ) (hs : 4 ≤ s) (p : ℕ → ℕ) (i : ℕ) :
    row s (shift r p) i + i = row s (cells r) i + p i := by
  unfold row
  have aux (g : ℕ → ℕ) : ∑ j ∈ range s, g j = (∑ j ∈ range (s-1), g (j+1)) + g 0 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ s by omega)] using sum_range_succ' g (s-1)
  rw [aux,aux (cells r i)]
  simp only [shift,Nat.succ_ne_zero,ite_false,ite_true,cells,mul_zero]
  omega

set_option maxHeartbeats 1800000 in
theorem bip (r s : ℕ) (hr : 4 ≤ r) (hs : 4 ≤ s) (hsr : s ≤ r) :
    ∃ f, Good r s f ∧ ∀ i < r, ∀ j < s, row s f i ≠ col r f j := by
  obtain ⟨hbd,hin,hrow,hcol⟩ := base r s hr hs
  by_cases h : ∃ a < r, ∃ b < s, row s (cells r) a = col r (cells r) b
  · obtain ⟨a,ha,b,hb,he⟩ := h
    obtain ⟨c,hc,hac⟩ : ∃ c < r, (c+1=a ∨ a+1=c) := by
      by_cases hz : a = 0
      · exact ⟨1,by omega,by omega⟩
      · exact ⟨a-1,by omega,by omega⟩
    let p := Equiv.swap a c
    have dis (i : ℕ) : p i ≤ i+1 ∧ i ≤ p i+1 ∧ (i=a → p i ≠ i) := by
      simp only [p,Equiv.swap_apply_def]
      split_ifs <;> omega
    have pm (i : ℕ) (hi : i < r) : p i < r := by
      simp only [p,Equiv.swap_apply_def]
      split_ifs <;> omega
    let f := shift r p
    have co (j : ℕ) : col r f j = col r (cells r) j := by
      by_cases hj : j = 0
      · subst j
        unfold col
        exact sum_nbij' p p (fun i hi => mem_range.mpr (pm _ (mem_range.mp hi)))
          (fun i hi => mem_range.mpr (pm _ (mem_range.mp hi)))
          (fun i _ => by simp [p]) (fun i _ => by simp [p]) (by simp [f,shift,cells])
      · simp [col,f,shift,hj]
    have ro (i : ℕ) : row s f i + i = row s (cells r) i + p i := shiftRow r s hs p i
    have gap (i k : ℕ) (h : i < k) : row s (cells r) i + 4 ≤ row s (cells r) k := by
      rw [row_formula,row_formula]
      have := Nat.mul_le_mul_left s (show i+1+1 ≤ k+1 by omega)
      rw [Nat.mul_add s (i+1),Nat.mul_one] at this
      omega
    have wide (j l : ℕ) (h : j < l) : col r (cells r) j + r*r ≤ col r (cells r) l := by
      rw [col_formula,col_formula]
      have := Nat.mul_le_mul_left (r*r) (show j+1 ≤ l from h)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    have narrow (i : ℕ) (hi : i < r) (k : ℕ) :
        row s f i < row s (cells r) k + r*r := by
      have t := Nat.mul_le_mul_left s (show i+1 ≤ r from hi)
      have u := Nat.mul_le_mul_left s (show 1 ≤ k+1 by omega)
      have v := Nat.mul_le_mul_right r hsr
      rw [Nat.mul_one] at u
      have q := ro i
      rw [row_formula] at q
      rw [row_formula]
      have := dis i
      omega
    refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i hi j hj
      by_cases hj0 : j = 0
      · subst j
        simpa [f,shift,cells] using hbd _ (pm _ hi) 0 (by omega)
      · simpa [f,shift,hj0] using hbd _ hi _ hj
    · intro i hi j hj k hk l hl eq
      have aux (i j) : f i j = cells r (if j = 0 then p i else i) j := by
        by_cases h0 : j = 0 <;> simp [f,shift,h0,cells]
      rw [aux,aux] at eq
      obtain ⟨e1,e2⟩ := hin _ (by split; exact pm i hi; exact hi) _ hj _
        (by split; exact pm k hk; exact hk) _ hl eq
      subst l
      exact ⟨by split at e1; exact p.injective e1; exact e1,rfl⟩
    · intro i hi k hk lt
      have := gap i k lt
      have := ro i
      have := ro k
      have := dis i
      have := dis k
      omega
    · intro j hj l hl lt
      rw [co,co]
      exact hcol _ hj _ hl lt
    · intro i hi j hj eq
      rw [co] at eq
      have d := dis i
      have t := ro i
      rcases lt_trichotomy j b with h|h|h
      · have w := wide j b h
        have t1 := Nat.mul_le_mul_left s (show a+1 ≤ r from ha)
        have t2 := Nat.mul_le_mul_left s (show 1 ≤ i+1 by omega)
        rw [Nat.mul_one] at t2
        have t3 := Nat.mul_le_mul_right r hsr
        rw [row_formula] at he t
        omega
      · subst j
        rcases lt_trichotomy i a with g|g|g
        · have := gap i a g
          omega
        · subst i
          omega
        · have := gap a i g
          omega
      · have := wide b j h
        have := narrow i hi a
        omega
  · push Not at h
    exact ⟨cells r, base r s hr hs, h⟩

section
variable {V : Type} [Fintype V]
def idx (S : Finset V) (f : V → ℕ) (x : V) := Hub19.rank S f (fun _ => 0) x - 1

theorem idx_lt (S : Finset V) (f : V → ℕ) {x} (hx : x ∈ S) : idx S f x < S.card := by
  have := (rank_ok S f (fun _ => 0)).1 x hx
  unfold idx
  omega

theorem idx_inj (S : Finset V) (f : V → ℕ) : Set.InjOn (idx S f) S := by
  intro x hx y hy h
  have ok := rank_ok S f (fun _ => 0)
  have := ok.1 x hx
  have := ok.1 y hy
  apply ok.2.1 hx hy
  unfold idx at h
  omega

theorem idx_mono (S : Finset V) (f : V → ℕ) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (h : idx S f x < idx S f y) : f x ≤ f y := by
  by_contra! hf
  have := (rank_ok S f (fun _ => 0)).2.2.2 y hy x hx hf
  unfold idx at h
  omega

theorem idx_sum (S : Finset V) (f : V → ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ S, g (idx S f x) = ∑ i ∈ range S.card, g i := by
  have he : S.image (idx S f) = range S.card := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => mem_range.mpr (idx_lt S f hx)
    · rw [card_image_of_injOn (idx_inj S f),card_range]
  rw [← he,sum_image (idx_inj S f)]

theorem deficit (S : Finset V) (f : V → ℕ) (q : ℕ) (hf : Set.InjOn f S)
    (h : ∀ x ∈ S, f x ≤ q) :
    (∑ x ∈ S, f x) + (∑ i ∈ range S.card, i) ≤ S.card*q := by
  let g := fun x => q - f x
  have ig : Set.InjOn g S := by
    intro x hx y hy e
    have := h x hx
    have := h y hy
    apply hf hx hy
    unfold g at e
    omega
  have step (x : V) (hx : x ∈ S) : idx S g x ≤ g x := by
    let A := S.filter fun a => before g (fun _ => 0) a x
    have hA : A ⊆ S := filter_subset _ _
    have hB : A.image g ⊆ range (g x+1) := by
      apply image_subset_iff.mpr
      intro a ha
      have hh := (mem_filter.mp ha).2
      unfold before at hh
      exact mem_range.mpr (by omega)
    have ht := card_le_card hB
    rw [card_range,card_image_of_injOn (ig.mono hA)] at ht
    exact Nat.sub_le_iff_le_add.mpr ht
  have t := idx_sum S g id
  simp only [id_eq] at t
  rw [←t,←sum_add_distrib]
  have ht : (∑ _ ∈ S, q) = S.card*q := by simp
  rw [←ht]
  apply sum_le_sum
  intro x hx
  have := step x hx
  have := h x hx
  unfold g at *
  omega
end

set_option maxHeartbeats 1200000 in
theorem gap (r s d q w i j : ℕ) (hr : 4 ≤ r) (hrd : r ≤ d) (hds : r+d ≤ s)
    (hj : j < s) (hw : w + (∑ k ∈ range d, k) ≤ d*q) :
    w + (r*q + col r (cells r) j) < s*q + row s (cells r) i := by
  have hs : 2*r ≤ s := by omega
  have u := sum_le_sum_of_subset (f := fun i : ℕ => i) (range_mono hrd)
  have v := Nat.mul_le_mul_right q hds
  have z := Nat.mul_le_mul_left (r*r) (show j+1 ≤ s from hj)
  have a := Nat.mul_le_mul_left s (show 1 ≤ i+1 by omega)
  have t := sum_range_id_mul_two s
  have h : 2*r*r*s + 2*r < 2*s + 2*r*(∑ k ∈ range s, k) + 2*r*r := by
    have hs' : s - 1 + 1 = s := by omega
    have w1 : (∑ k ∈ range s, k)*2 + s = s*s := by
      rw [t,←Nat.mul_succ,Nat.succ_eq_add_one,hs']
    have n : r*s*(s-2*r) + 2*r*r*s = r*s*s := by
      have eq := congrArg (fun k => r*s*k) (Nat.sub_add_cancel hs)
      nlinarith only [eq]
    have e := Nat.mul_le_mul_left r (show s - 2*r ≤ s*(s-2*r) by
      exact Nat.le_mul_of_pos_left _ (by omega))
    have c := congrArg (fun k => r*k) (Nat.sub_add_cancel hs)
    have b := congrArg (fun k => r*k) w1
    have k : r*s + 2*r < r*s*(s-2*r) + 2*s + 2*r*r := by nlinarith only [e,c,hs,hr]
    nlinarith only [n,k,b]
  rw [col_formula,row_formula]
  nlinarith only [h,u,v,z,a,hw]

section
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}

structure Cut (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop where
  cover : ∀ x, x ∈ A ∨ x ∈ B
  left : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y

def pairEdge (p : V × V) := s(p.1,p.2)
def spare (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  G.edgeFinset \ (A ×ˢ B).image pairEdge
def segment (E : Finset (Sym2 V)) (v : V) := E.filter fun e => v ∈ e

omit [Fintype V] [DecidableEq V] in
theorem Cut.sep (H : Cut G A B) {x y} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  (H.cross x hx y hy).ne

omit [Fintype V] [DecidableEq V] in
theorem Cut.inc (H : Cut G A B) : Set.InjOn (@pairEdge V) ↑(A ×ˢ B) := by
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq e
  rcases Sym2.eq_iff.mp e with h|h
  · exact Prod.ext h.1 h.2
  · exact False.elim (H.sep (mem_product.mp hp).1 (mem_product.mp hq).2 h.1)

theorem Cut.sub (H : Cut G A B) : (A ×ˢ B).image pairEdge ⊆ G.edgeFinset := by
  apply image_subset_iff.mpr
  rintro ⟨x,y⟩ h
  exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (H.cross _ (mem_product.mp h).1 _ (mem_product.mp h).2))

theorem Cut.none (H : Cut G A B) (x : V) (hx : x ∈ A) :
    segment (spare G A B) x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e
  induction e using Sym2.inductionOn with
  | _ y z =>
    intro he
    obtain ⟨ht,hx'⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ht
    have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp h1)
    rcases Sym2.mem_iff.mp hx' with rfl|rfl
    · rcases H.cover z with hz|hz
      · exact H.left _ hx _ hz ha
      · exact h2 (mem_image.mpr ⟨(_,z),mem_product.mpr ⟨hx,hz⟩,rfl⟩)
    · rcases H.cover y with hy|hy
      · exact H.left _ hx _ hy ha.symm
      · exact h2 (mem_image.mpr ⟨(_,y),mem_product.mpr ⟨hx,hy⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩)

theorem Cut.split (H : Cut G A B) (v : V) (f : Sym2 V → ℕ) (L : V → V → ℕ)
    (hf : ∀ x ∈ A, ∀ y ∈ B, f s(x,y) = L x y) :
    (∑ e ∈ G.incidenceFinset v, f e) =
    (∑ e ∈ segment (spare G A B) v, f e) +
    ((if v ∈ A then ∑ y ∈ B, L v y else 0) + (if v ∈ B then ∑ x ∈ A, L x v else 0)) := by
  have z : spare G A B ∪ (A ×ˢ B).image pairEdge = G.edgeFinset := sdiff_union_of_subset H.sub
  rw [incidenceFinset_eq_filter,sum_filter,←z,
    sum_union (show Disjoint (spare G A B) ((A ×ˢ B).image pairEdge) from Finset.sdiff_disjoint),
    sum_image H.inc,segment,sum_filter]
  congr 1
  calc
    _ = ∑ p ∈ A ×ˢ B, ((if v = p.1 then L p.1 p.2 else 0) +
        (if v = p.2 then L p.1 p.2 else 0)) := by
      apply sum_congr rfl
      rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      have ne := H.sep hx hy
      simp only [pairEdge,Sym2.mem_iff,hf _ hx _ hy]
      split_ifs <;> grind
    _ = _ := by
      rw [sum_add_distrib,sum_product,sum_product_right]
      simp [sum_ite_irrel]

theorem Cut.count (H : Cut G A B) (y : V) (hy : y ∈ B) :
    (segment (spare G A B) y).card + A.card = G.degree y := by
  have h : y ∉ A := fun ha => H.sep ha hy rfl
  simpa [hy,h] using (H.split y (fun _ => 1) (fun _ _ => 1) (by intros; rfl)).symm

theorem Cut.label (H : Cut G A B) (c : Sym2 V → ℕ)
    (ci : Set.InjOn c (spare G A B)) (cb : ∀ e ∈ spare G A B, 1 ≤ c e ∧ c e ≤ (spare G A B).card)
    (L : V → V → ℕ)
    (li : ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, L x y = L x' y' → x = x' ∧ y = y')
    (lb : ∀ x ∈ A, ∀ y ∈ B, 1 ≤ L x y ∧ L x y ≤ A.card*B.card) :
    ∃ f, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      (∀ e ∈ spare G A B, f e = c e) ∧
      (∀ x ∈ A, ∀ y ∈ B, f s(x,y) = (spare G A B).card + L x y) := by
  let q := (spare G A B).card
  let g : (A ×ˢ B : Finset _) → Sym2 V := fun p => pairEdge p.val
  have gi : Function.Injective g := fun u v h => Subtype.ext (H.inc u.property v.property h)
  let d : (A ×ˢ B : Finset _) → ℕ := fun p => q + L p.val.1 p.val.2
  let f := Function.extend g d c
  have rest (e) (he : e ∈ spare G A B) : f e = c e := by
    apply Function.extend_apply'
    rintro ⟨x,rfl⟩
    exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨_,x.property,rfl⟩)
  have cr (x) (hx : x ∈ A) (y) (hy : y ∈ B) : f s(x,y) = q + L x y :=
    gi.extend_apply d c ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  have eq : q + A.card*B.card = G.edgeFinset.card := by
    have h := card_sdiff_add_card_eq_card H.sub
    rw [card_image_of_injOn H.inc,card_product] at h
    exact h
  have part (e) (he : e ∈ G.edgeFinset) :
      (e ∈ spare G A B ∧ f e = c e ∧ 1 ≤ f e ∧ f e ≤ q) ∨
      (∃ x ∈ A, ∃ y ∈ B, s(x,y) = e ∧ f e = q + L x y ∧ q < f e ∧ f e ≤ G.edgeFinset.card) := by
    by_cases h : e ∈ (A ×ˢ B).image pairEdge
    · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have ht := lb x hx y hy
      right
      refine ⟨x,hx,y,hy,rfl,cr _ hx _ hy,?_⟩
      change q < f s(x,y) ∧ f s(x,y) ≤ G.edgeFinset.card
      rw [cr x hx y hy,← eq]
      exact ⟨by omega,Nat.add_le_add_left ht.2 q⟩
    · have hh : e ∈ spare G A B := mem_sdiff.mpr ⟨he,h⟩
      exact Or.inl ⟨hh,rest _ hh,by rw [rest _ hh]; exact cb _ hh⟩
  refine ⟨f,?_,rest,cr⟩
  rw [←coe_edgeFinset]
  apply cover_Icc
  · intro e he u hu h
    rcases part e he with ⟨a,b,_,m⟩|⟨x,hx,y,hy,h1,h2,h3,_⟩ <;>
      rcases part u hu with ⟨a',b',_,m'⟩|⟨x',hx',y',hy',h1',h2',h3',_⟩
    · exact ci a a' (b.symm.trans (h.trans b'))
    · omega
    · omega
    · obtain ⟨rfl,rfl⟩ := li _ hx _ hy _ hx' _ hy' (by omega)
      exact h1.symm.trans h1'
  · intro e he
    rcases part e he with ⟨_,_,_,_⟩|⟨x,_,y,_,_,_,_,_⟩ <;> omega

set_option maxHeartbeats 2300000 in
theorem Cut.assemble (H : Cut G A B) (hr : 4 ≤ A.card) (hs : 4 ≤ B.card)
    (h : (B.card ≤ A.card ∧ ∀ y ∈ B, segment (spare G A B) y = ∅) ∨
      ∀ y ∈ B, A.card ≤ (segment (spare G A B) y).card ∧
      A.card + (segment (spare G A B) y).card ≤ B.card) : Magic G := by
  let E := spare G A B
  let r := A.card
  let s := B.card
  let q := E.card
  obtain ⟨c,ci,cb⟩ := small_numbers E
  let w := fun y => ∑ e ∈ segment E y, c e
  let a := idx A (fun _ => 0)
  let b := idx B w
  have ax (x) (hx : x ∈ A) : a x < r := idx_lt _ _ hx
  have by' (y) (hy : y ∈ B) : b y < s := idx_lt _ _ hy
  have ai : Set.InjOn a A := idx_inj _ _
  have bi : Set.InjOn b B := idx_inj _ _
  obtain ⟨F,good,sep⟩ : ∃ F, Good r s F ∧ ∀ x ∈ A, ∀ y ∈ B,
      s*q + row s F (a x) ≠ w y + (r*q + col r F (b y)) := by
    rcases h with hh|hh
    · obtain ⟨F,g,ne⟩ := bip r s hr hs hh.1
      have ez : E = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e
        induction e using Sym2.inductionOn with
        | _ x y =>
          intro he
          have h1 : s(x,y) ∈ segment E x := mem_filter.mpr ⟨he,Sym2.mem_iff.mpr (.inl rfl)⟩
          rcases H.cover x with hx|hx
          · rw [show segment E x = ∅ from H.none x hx] at h1
            exact notMem_empty _ h1
          · rw [show segment E x = ∅ from hh.2 x hx] at h1
            exact notMem_empty _ h1
      exact ⟨F,g,fun x hx y hy => by simpa [w,q,ez,segment] using ne _ (ax x hx) _ (by' y hy)⟩
    · refine ⟨cells r,base _ _ hr hs,?_⟩
      intro x hx y hy
      have d := hh y hy
      have sub : segment E y ⊆ E := filter_subset _ _
      exact (gap r s _ q (w y) (a x) (b y) hr d.1 d.2 (by' y hy)
        (deficit _ c q (ci.mono sub) (fun e he => (cb e (sub he)).2))).ne.symm
  let L := fun x y => F (a x) (b y)
  have li : ∀ x ∈ A, ∀ y ∈ B, ∀ u ∈ A, ∀ v ∈ B, L x y = L u v → x = u ∧ y = v := by
    intro x hx y hy u hu v hv e
    have t := good.2.1 _ (ax x hx) _ (by' y hy) _ (ax u hu) _ (by' v hv) e
    exact ⟨ai hx hu t.1,bi hy hv t.2⟩
  obtain ⟨f,bj,fe,fc⟩ := H.label c ci cb L li fun x hx y hy => good.1 _ (ax x hx) _ (by' y hy)
  let W := fun v => ∑ e ∈ G.incidenceFinset v, f e
  have calcW (v) : W v = w v +
      ((if v ∈ A then s*q + row s F (a v) else 0) +
       (if v ∈ B then r*q + col r F (b v) else 0)) := by
    have h1 : ∑ e ∈ segment E v, f e = w v :=
      sum_congr rfl fun e he => fe e (mem_filter.mp he).1
    have h2 : ∑ y ∈ B, (q + L v y) = s*q + row s F (a v) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      exact congrArg (s*q + ·) (idx_sum B w (F (a v)))
    have h3 : ∑ x ∈ A, (q + L x v) = r*q + col r F (b v) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      exact congrArg (r*q + ·) (idx_sum A (fun _ => 0) (fun i => F i (b v)))
    unfold W
    rw [H.split v f (fun x y => q + L x y) fc,h2,h3]
    exact congrArg (· + _) h1
  have wa (x) (hx : x ∈ A) : W x = s*q + row s F (a x) := by
    have no : x ∉ B := fun hy => H.sep hx hy rfl
    have z : w x = 0 := by unfold w; rw [show segment E x = ∅ from H.none x hx,sum_empty]
    simp [calcW,hx,no,z]
  have wb (y) (hy : y ∈ B) : W y = w y + (r*q + col r F (b y)) := by
    have no : y ∉ A := fun hx => H.sep hx hy rfl
    simp [calcW,hy,no]
  have ma (x) (hx : x ∈ A) (u) (hu : u ∈ A) (e : a x < a u) : W x < W u := by
    rw [wa x hx,wa u hu]
    exact Nat.add_lt_add_left (good.2.2.1 _ (ax x hx) _ (ax u hu) e) _
  have mb (y) (hy : y ∈ B) (v) (hv : v ∈ B) (e : b y < b v) : W y < W v := by
    rw [wb y hy,wb v hv]
    exact Nat.add_lt_add_of_le_of_lt (idx_mono B w hy hv e)
      (Nat.add_lt_add_left (good.2.2.2 _ (by' y hy) _ (by' v hv) e) _)
  refine ⟨f,bj,?_⟩
  intro x y eq
  change W x = W y at eq
  rcases H.cover x with hx|hx <;> rcases H.cover y with hy|hy
  · rcases lt_trichotomy (a x) (a y) with g|g|g
    · exact False.elim ((ma _ hx _ hy g).ne eq)
    · exact ai hx hy g
    · exact False.elim ((ma _ hy _ hx g).ne eq.symm)
  · rw [wa _ hx,wb _ hy] at eq
    exact False.elim (sep _ hx _ hy eq)
  · rw [wb _ hx,wa _ hy] at eq
    exact False.elim (sep _ hy _ hx eq.symm)
  · rcases lt_trichotomy (b x) (b y) with g|g|g
    · exact False.elim ((mb _ hx _ hy g).ne eq)
    · exact bi hx hy g
    · exact False.elim ((mb _ hy _ hx g).ne eq.symm)
end

theorem done {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hp : G.IsCompleteMultipartite) (hn : 3 ≤ Fintype.card V) :
    Magic G := by
  by_cases near : Fintype.card V ≤ G.maxDegree + 3
  · exact Conjectures.AntimagicGraphs.HighMaxDegreeYilma V G hc hn near
  let _ : Nonempty V := hc.nonempty
  obtain ⟨u,hu⟩ := G.exists_maximal_degree_vertex
  let B := G.neighborFinset u
  let A := univ \ B
  have bn : B.card = G.maxDegree := by rw [hu]; exact card_neighborFinset_eq_degree _ _
  have an (x : V) : (univ \ G.neighborFinset x).card + G.degree x = Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ (G.neighborFinset x))
    rwa [card_neighborFinset_eq_degree,card_univ] at h
  have ra : A.card + B.card = Fintype.card V := by rw [bn,hu];exact an u
  have hr : 4 ≤ A.card := by omega
  have ia (x) : x ∈ A ↔ ¬ G.Adj u x := by simp [A,B]
  have ib (y) : y ∈ B ↔ G.Adj u y := G.mem_neighborFinset u y
  have T (x y z : V) (h : ¬ G.Adj x y) (g : ¬ G.Adj y z) : ¬ G.Adj x z :=
    hp.trans x y z h g
  have H : Cut G A B := by
    constructor
    · intro x
      by_cases h : x ∈ B
      · exact Or.inr h
      · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    · intro x hx y hy
      exact T _ u _ (fun e => (ia x).mp hx e.symm) ((ia y).mp hy)
    · intro x hx y hy
      by_contra h
      exact T _ _ _ ((ia x).mp hx) h ((ib y).mp hy)
  have hs : A.card ≤ B.card := by
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w,hw⟩ := exists_ne u
    obtain ⟨v,hv'⟩ := (G.degree_pos_iff_exists_adj u).mp ((hc u w).degree_pos_left (Ne.symm hw))
    have hv := (ib v).mpr hv'
    have := H.count v hv
    have := G.degree_le_maxDegree v
    omega
  by_cases hi : ∀ y ∈ B, ∀ z ∈ B, ¬ G.Adj y z
  · have K : Cut G B A :=
      ⟨fun x => (H.cover x).symm,hi,fun y hy x hx => (H.cross x hx y hy).symm⟩
    apply K.assemble (by omega) hr
    refine Or.inl ⟨hs,?_⟩
    intro x hx
    have eq := K.count x hx
    have := G.degree_le_maxDegree x
    exact card_eq_zero.mp (by omega)
  · push Not at hi
    obtain ⟨v,hv,w,hw,hwv⟩ := hi
    apply H.assemble hr (by omega)
    right
    intro y hy
    have eq := H.count y hy
    have lim := G.degree_le_maxDegree y
    obtain ⟨z,hz,hyz⟩ : ∃ z ∈ B, G.Adj y z := by
      by_cases adj : G.Adj y v
      · exact ⟨v,hv,adj⟩
      · exact ⟨w,hw,by by_contra h;exact T v y w (fun t => adj t.symm) h hwv⟩
    let C := univ \ G.neighborFinset z
    have no (x) (hx : x ∈ C) : ¬ G.Adj z x :=
      fun e => (mem_sdiff.mp hx).2 ((G.mem_neighborFinset z x).mpr e)
    have sub : A ∪ C ⊆ G.neighborFinset y := by
      intro x hx
      apply (G.mem_neighborFinset y x).mpr
      rcases mem_union.mp hx with ha|hx
      · exact (H.cross x ha y hy).symm
      · by_contra h
        exact T y x z h (fun a => no x hx a.symm) hyz
    have dis : Disjoint A C := disjoint_left.mpr fun x hx ha => no x ha (H.cross x hx z hz).symm
    have d := card_le_card sub
    rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree] at d
    have zc : C.card + G.degree z = Fintype.card V := an z
    have := G.degree_le_maxDegree z
    omega
end
end GridProof

theorem Conjectures.AntimagicGraphs.CompleteMultipartiteComplete : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsCompleteMultipartite → 3 ≤ Fintype.card V → IsAntimagic G) := by
  intro IsAntimagic V _ _ G _ hc hp hn
  exact GridProof.done G hc hp hn
