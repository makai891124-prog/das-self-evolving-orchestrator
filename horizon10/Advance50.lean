namespace Advance50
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

def A : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [1,8,6,9,3,4,2,0,5,7],
   [2,5,0,4,9,8,7,3,1,6],
   [3,0,4,1,8,7,9,2,6,5],
   [4,9,7,2,5,6,3,1,0,8],
   [5,6,3,8,7,0,1,9,2,4],
   [6,4,1,0,2,9,5,8,7,3],
   [7,3,8,5,0,2,4,6,9,1],
   [8,7,9,6,1,3,0,5,4,2],
   [9,2,5,7,6,1,8,4,3,0]]

def B : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [2,9,3,6,1,8,7,4,0,5],
   [1,8,5,7,0,4,9,6,3,2],
   [4,2,8,9,5,6,3,0,1,7],
   [3,7,1,4,2,0,8,5,9,6],
   [6,4,9,0,3,7,2,8,5,1],
   [7,3,6,8,9,1,5,2,4,0],
   [8,5,7,1,6,3,0,9,2,4],
   [9,0,4,5,7,2,1,3,6,8],
   [5,6,0,2,8,9,4,1,7,3]]

def C : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [3,5,7,6,9,0,8,2,1,4],
   [4,7,8,9,3,1,2,6,5,0],
   [1,9,6,8,7,3,0,5,4,2],
   [2,4,1,7,6,9,5,0,3,8],
   [7,3,0,2,8,6,4,1,9,5],
   [5,6,9,4,1,2,3,8,0,7],
   [9,2,3,0,5,8,1,4,7,6],
   [6,8,5,1,0,4,7,9,2,3],
   [8,0,4,5,2,7,9,3,6,1]]

def A2 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [1,8,6,9,3,4,2,0,5,7],
   [2,5,4,0,9,8,7,3,1,6],
   [3,4,0,1,8,7,9,2,6,5],
   [4,9,7,2,5,6,3,1,0,8],
   [5,6,3,8,7,0,1,9,2,4],
   [6,0,1,4,2,9,5,8,7,3],
   [7,3,8,5,0,2,4,6,9,1],
   [8,7,9,6,1,3,0,5,4,2],
   [9,2,5,7,6,1,8,4,3,0]]

def C2 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [3,5,7,4,9,0,8,2,1,6],
   [4,7,8,9,3,1,2,6,5,0],
   [1,9,4,8,7,3,0,5,6,2],
   [2,6,1,7,8,9,5,0,3,4],
   [7,3,0,2,6,8,4,1,9,5],
   [5,4,9,6,1,2,3,8,0,7],
   [9,2,3,0,5,6,1,4,7,8],
   [6,8,5,1,0,4,7,9,2,3],
   [8,0,6,5,2,7,9,3,4,1]]

theorem borders :
    latin A labels = true ∧ latin A2 labels = true ∧
    latin B [0,2,1,4,3,6,7,8,9,5] = true ∧
    latin C [0,3,4,1,2,7,5,9,6,8] = true ∧
    latin C2 [0,3,4,1,2,7,5,9,6,8] = true := by decide

theorem outer :
    pairs A B = 91 ∧ pairs A2 B = 90 ∧
    pairs B C = 90 ∧ pairs B C2 = 90 := by decide

theorem crossed :
    pairs A C = 90 ∧ pairs A2 C = 88 ∧
    pairs A C2 = 89 ∧ pairs A2 C2 = 91 := by decide

theorem interaction :
    pairs A C + pairs A2 C2 = pairs A C2 + pairs A2 C + 4 := by
  rw [crossed.1,crossed.2.2.2,crossed.2.2.1,crossed.2.1]

-- A path may revisit the current state. Its first departure must also
-- respect the threshold. Isolation is an explicit premise here.
inductive Path {α : Type} (R : α → α → Prop) (accept : α → Prop) : α → α → Prop where
  | stay (x) : Path R accept x x
  | step {x y z} : R x y → accept y → Path R accept y z → Path R accept x z

theorem isolated {α : Type} {R : α → α → Prop} {accept : α → Prop}
    {x y : α} (p : Path R accept x y) :
    (∀ v, R x v → accept v → v = x) → y = x := by
  induction p with
  | stay => intro _; rfl
  | step edge ok _ ih =>
    intro h
    cases h _ edge ok
    exact ih h

#print axioms borders
#print axioms outer
#print axioms crossed
#print axioms interaction
#print axioms isolated
end Advance50
