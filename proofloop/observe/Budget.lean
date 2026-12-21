/- Finite cost identities only. The histories and measurements are empirical. -/
namespace Budget
def charge (loss queries fee : Nat) := loss + queries * fee
theorem cancel {x y : Nat} : ∀ n : Nat, x + n ≤ y + n → x ≤ y
| 0, h => h
| n+1, h => cancel n (Nat.le_of_succ_le_succ h)
theorem same_price {x y : Nat} (calls price : Nat) :
    charge x calls price ≤ charge y calls price ↔ x ≤ y :=
  ⟨fun h => cancel (calls * price) h,
   fun h => Nat.add_le_add_right h _⟩

theorem weak {x y n m : Nat} (price : Nat) (h : x ≤ y) (g : n ≤ m) :
    charge x n price ≤ charge y m price :=
  Nat.add_le_add h (Nat.mul_le_mul_right price g)

theorem flat (n p : Nat) :
    ¬ (charge n 15 p < charge n 15 p) :=
  Nat.lt_irrefl _

theorem swap (x a b price : Nat) :
    charge x (a+b) price = charge x (b+a) price :=
  congrArg (fun z => charge x z price) (Nat.add_comm a b)

theorem balanced (x price : Nat) :
    charge x (12+18) price = charge x (15+15) price := rfl
#print axioms same_price
#print axioms weak
#print axioms flat
#print axioms swap
#print axioms balanced
end Budget
