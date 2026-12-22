-- Standalone finite checks. These are near triples, not a proof of existence.
namespace Border48
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def labels : List Nat := [0,1,2,3,4,5,6,7,8,9]
def entry : List Nat → Nat → Nat
  | [], _ => 10
  | x :: _, 0 => x
  | _ :: tail, k+1 => entry tail k
def col (q : List (List Nat)) (j : Nat) : List Nat :=
  q.map fun row => entry row j
def good (x : List Nat) : Bool :=
  x.length == 10 && labels.all (fun i => x.contains i)
def latin (q : List (List Nat)) (border : List Nat) : Bool :=
  q.length == 10 && q.head? == some labels && col q 0 == border &&
  q.all good && labels.all (fun j => good (col q j))
def pairs (a b : List (List Nat)) : Nat :=
  (a.flatten.zip b.flatten).eraseDups.length

def A276 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [1,9,3,8,0,4,2,6,5,7],
   [2,4,7,5,3,8,9,0,1,6],
   [3,0,9,1,8,6,5,2,7,4],
   [4,5,1,6,2,7,3,9,0,8],
   [5,7,4,2,9,3,1,8,6,0],
   [6,2,8,9,7,0,4,5,3,1],
   [7,8,6,4,5,9,0,1,2,3],
   [8,3,5,0,6,1,7,4,9,2],
   [9,6,0,7,1,2,8,3,4,5]]

def A277 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [1,9,3,8,0,4,2,6,5,7],
   [2,4,6,5,3,7,9,0,1,8],
   [3,0,9,1,7,8,5,2,6,4],
   [4,5,1,7,2,3,8,9,0,6],
   [5,8,4,2,9,6,1,3,7,0],
   [6,2,7,9,8,0,4,5,3,1],
   [7,6,8,4,5,9,0,1,2,3],
   [8,3,5,0,6,1,7,4,9,2],
   [9,7,0,6,1,2,3,8,4,5]]

def A278 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [1,9,0,8,3,4,7,2,5,6],
   [2,4,6,5,1,8,9,3,7,0],
   [3,2,9,0,8,7,5,1,6,4],
   [4,5,1,6,7,0,2,9,3,8],
   [5,6,4,2,9,3,1,8,0,7],
   [6,7,8,9,0,1,4,5,2,3],
   [7,8,3,4,5,9,0,6,1,2],
   [8,0,5,7,2,6,3,4,9,1],
   [9,3,7,1,6,2,8,0,4,5]]

def B : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [2,8,5,0,7,1,4,3,9,6],
   [1,6,4,2,8,9,0,5,7,3],
   [4,3,7,5,6,2,8,9,0,1],
   [3,7,6,4,0,8,9,2,1,5],
   [6,5,0,8,9,7,3,1,4,2],
   [7,9,3,1,2,4,5,0,6,8],
   [8,2,9,7,3,6,1,4,5,0],
   [9,4,1,6,5,0,2,8,3,7],
   [5,0,8,9,1,3,7,6,2,4]]

def C : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [3,5,6,2,9,8,7,0,1,4],
   [4,0,8,9,7,3,1,2,6,5],
   [1,7,3,4,5,0,2,8,9,6],
   [2,8,9,0,3,1,4,6,5,7],
   [7,3,5,6,0,4,8,9,2,1],
   [5,2,1,7,8,6,9,4,3,0],
   [9,4,7,1,6,2,3,5,0,8],
   [6,9,0,8,1,7,5,3,4,2],
   [8,6,4,5,2,9,0,1,7,3]]

theorem boundary :
    latin B [0,2,1,4,3,6,7,8,9,5] = true ∧
    latin C [0,3,4,1,2,7,5,9,6,8] = true ∧
    pairs B C = 100 := by decide

theorem first :
    latin A276 labels = true ∧ pairs A276 B = 88 ∧ pairs A276 C = 88 := by decide

theorem second :
    latin A277 labels = true ∧ pairs A277 B = 86 ∧ pairs A277 C = 91 := by decide

theorem third :
    latin A278 labels = true ∧ pairs A278 B = 84 ∧ pairs A278 C = 94 := by decide

-- Two mutually exclusive budget-specific requirements on the first
-- irreversible release. An informer that arrives later cannot meet both.
theorem irreversible (α : Type) (u : α) (small two : α → Prop)
    (oneOnly : ∀ a, small a → a = u) (noTwo : ¬ two u)
    (choose : Bool → α) (early : choose false = choose true)
    (oneOK : small (choose false)) : ¬ two (choose true) := by
  intro h
  exact noTwo ((Eq.trans early.symm (oneOnly _ oneOK)) ▸ h)

#print axioms boundary
#print axioms first
#print axioms second
#print axioms third
#print axioms irreversible
end Border48
