/- A logical specification for the paired comparison induced by prefer.9.
   Each row contains candidate and reference loss for exactly one case. -/
namespace Evidence
def left : List (Nat × Nat) → Nat
| [] => 0
| (a,_)::xs => a + left xs
def right : List (Nat × Nat) → Nat
| [] => 0
| (_,b)::xs => b + right xs
def safe : List (Nat × Nat) → Prop
| [] => True
| (a,b)::xs => a ≤ b ∧ safe xs
def gain : List (Nat × Nat) → Prop
| [] => False
| (a,b)::xs => a < b ∨ gain xs

theorem weak : ∀ xs, safe xs → left xs ≤ right xs
| [], _ => Nat.le_refl 0
| (_a,_b)::xs, h => Nat.add_le_add h.1 (weak xs h.2)

theorem total : ∀ xs, safe xs → gain xs → left xs < right xs
| [], _, h => False.elim h
| (_a,_b)::xs, h, g =>
  Or.elim g
    (fun lt => Nat.add_lt_add_of_lt_of_le lt (weak xs h.2))
    (fun rest => Nat.add_lt_add_of_le_of_lt h.1 (total xs h.2 rest))

def outlier := [(0,100),(9,1),(9,1),(9,1)]
theorem aggregate : left outlier < right outlier := by decide
theorem counterexample : ¬safe outlier := fun h =>
  (by decide : ¬ ((9:Nat) ≤ 1)) h.2.1

#print axioms weak
#print axioms total
#print axioms aggregate
#print axioms counterexample
end Evidence
