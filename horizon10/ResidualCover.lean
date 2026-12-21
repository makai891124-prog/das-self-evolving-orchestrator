/- A transversal of the hypergraph of cheap lines gives an upper bound
   on the number that can be used simultaneously. Cells are indices. -/
namespace ResidualCover

def Separate (x y : List Nat) : Prop := ∀ z, z ∈ x → z ∈ y → False

def Hits (cells : List Nat) (lines : List (List Nat)) : Prop :=
  ∀ line, line ∈ lines → ∃ z, z ∈ line ∧ z ∈ cells

theorem removeHit (z : Nat) (cells : List Nat) (h : z ∈ cells) :
    ∃ rest : List Nat, rest.length.succ = cells.length ∧
      ∀ w, w ≠ z → w ∈ cells → w ∈ rest := by
  induction cells with
  | nil => cases h
  | cons a t ih =>
    cases h with
    | head =>
      refine ⟨t, rfl, ?_⟩
      intro w ne hw
      cases hw with
      | head => exact False.elim (ne rfl)
      | tail _ p => exact p
    | tail _ hz =>
      obtain ⟨r, e, keep⟩ := ih hz
      refine ⟨a :: r, congrArg Nat.succ e, ?_⟩
      intro w ne hw
      cases hw with
      | head => exact .head _
      | tail _ p => exact .tail _ (keep w ne p)

theorem packingBound (lines : List (List Nat)) (cells : List Nat)
    (independent : lines.Pairwise Separate) (cover : Hits cells lines) :
    lines.length ≤ cells.length := by
  induction lines generalizing cells with
  | nil => exact Nat.zero_le _
  | cons line tail ih =>
    have sep := List.pairwise_cons.mp independent
    obtain ⟨z, hz, hc⟩ := cover line (.head _)
    obtain ⟨reduced, e, keep⟩ := removeHit z cells hc
    have rest : Hits reduced tail := by
      intro row h
      obtain ⟨w, hw, hcw⟩ := cover row (.tail _ h)
      have neq : w ≠ z := by
        intro eq
        exact sep.1 row h z hz (eq ▸ hw)
      exact ⟨w, hw, keep w neq hcw⟩
    have bound := Nat.succ_le_succ (ih _ sep.2 rest)
    exact Nat.le_trans bound (Nat.le_of_eq e)

theorem obstruction (lines : List (List Nat)) (cells : List Nat)
    (independent : lines.Pairwise Separate) (cover : Hits cells lines)
    (r paid budget : Nat) (need : 2 * r ≤ paid + lines.length)
    (tight : budget + cells.length < 2 * r) : ¬ paid ≤ budget := by
  intro h
  have lower := Nat.le_trans need (Nat.add_le_add h (packingBound lines cells independent cover))
  exact Nat.not_le_of_lt tight lower

#print axioms ResidualCover.removeHit
#print axioms ResidualCover.packingBound
#print axioms ResidualCover.obstruction
end ResidualCover
