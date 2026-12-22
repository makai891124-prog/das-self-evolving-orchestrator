namespace Transit51

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

-- The argument for the premise d ≤ rest uses the row and column sums
-- of the overlay table. No bound on a global MOLS search is asserted.
theorem labelLoss (d rest : Nat) (h : d ≤ rest) (lo : d + rest ≤ 4) : d ≤ 2 := by
  have h' : d+d ≤ 4 := Nat.le_trans (Nat.add_le_add_left h d) lo
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n+3 =>
    have h6 : 6 ≤ n+3+(n+3) :=
      Nat.add_le_add (Nat.le_add_left 3 n) (Nat.le_add_left 3 n)
    exact False.elim ((by decide : ¬ (6 ≤ 4)) (Nat.le_trans h6 h'))

-- The exclusion premise is supplied by the finite matching searches.
theorem conditionalBound (x y z : Nat) (hx : x ≤ 100) (hy : y ≤ 100) (hz : z ≤ 100)
    (balanced : 90 ≤ x → 90 ≤ y → 90 ≤ z → x ≤ 95 ∧ y ≤ 95) :
    x + y + z ≤ 290 := by
  cases Nat.le_total 90 x with
  | inr h =>
    have a : x ≤ 90 := h
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add a hy) hz) (by decide)
  | inl a =>
    cases Nat.le_total 90 y with
    | inr h =>
      have b : y ≤ 90 := h
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hx b) hz) (by decide)
    | inl b =>
      cases Nat.le_total 90 z with
      | inr h =>
        have c : z ≤ 90 := h
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hx hy) c) (by decide)
      | inl c =>
        have w := balanced a b c
        exact Nat.add_le_add (Nat.add_le_add w.1 w.2) hz

-- Concrete vertex labels from transit51.json. Neighbours are distinct
-- triples agreeing in two coordinates.
abbrev Node := Nat × Nat × Nat
def nodes : List Node := [
  (0,1,2),(3,1,2),(0,1,4),(0,1,5),(0,1,6),(0,1,7),
  (0,1,8),(0,1,9),(0,1,10),(0,1,11),(0,1,12),(0,1,13),
  (0,1,14),(0,1,15),(0,1,16),(0,1,17),(0,1,18),(0,1,19),
  (0,1,20),(0,1,21),(0,1,22),(0,1,23),(0,1,24),(0,1,25),
  (0,1,26),(0,1,27),(28,1,4),(28,1,5),(29,1,5),(30,1,5),
  (31,1,5),(32,1,5),(33,1,5),(34,1,5),(35,1,5),(31,1,6),
  (36,1,7),(37,1,7),(31,1,9),(31,1,10),(38,1,10),(39,1,11),
  (31,1,13),(40,1,14),(41,1,14),(39,1,14),(42,1,14),(43,1,14),
  (44,1,14),(45,1,14),(31,1,16),(46,1,23),(28,1,23),(29,1,23),
  (31,1,23),(28,1,47),(28,1,48),(30,1,49),(30,1,48),(31,1,50),
  (31,1,51),(35,1,48),(37,1,52),(37,1,53),(39,54,11),(39,1,55),
  (42,1,56),(42,1,57),(43,1,56),(44,1,56),(58,1,47),(59,1,47),
  (60,1,49),(61,1,55),(62,1,56),(63,1,56),(63,1,57),(58,1,64),
  (58,1,65),(58,1,66),(59,1,67),(60,1,68),(60,1,69),(60,1,70),
  (60,1,71),(63,1,72),(63,1,73),(63,1,74),(63,1,75),(76,1,73),
  (77,1,73),(78,1,73),(79,1,73),(77,1,80),(81,1,80),(82,1,80)]
def changed : Node := (39,54,11)
def previous : Node := (39,1,11)
def touches (a b : Node) : Bool :=
  let x := a.1 == b.1
  let y := a.2.1 == b.2.1
  let z := a.2.2 == b.2.2
  !(a == b) && ((x && y) || (y && z) || (x && z))

theorem soleChange :
    nodes.length = 96 ∧ nodes.filter (fun p => !(p.2.1 == 1)) = [changed] := by decide
theorem onlyReturn : nodes.filter (touches changed) = [previous] := by decide

theorem fewerChoices :
    (nodes.filter (touches (0,1,11))).length = 25 ∧
    (nodes.filter (touches previous)).length = 4 := by decide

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

def a : List (List Nat) := [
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
def b : List (List Nat) := [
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
def c : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [3,5,7,4,9,0,8,2,1,6],
   [4,7,6,9,3,1,2,8,5,0],
   [1,9,8,6,7,3,0,5,4,2],
   [2,8,1,7,6,9,5,0,3,4],
   [7,3,0,2,8,4,1,6,9,5],
   [5,6,9,8,1,2,3,4,0,7],
   [9,2,3,0,5,6,4,1,7,8],
   [6,4,5,1,0,8,7,9,2,3],
   [8,0,4,5,2,7,9,3,6,1]]
def a2 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [1,8,6,9,3,4,2,0,5,7],
   [2,5,0,4,9,8,7,3,1,6],
   [3,0,4,1,8,7,9,2,6,5],
   [4,9,7,2,5,6,3,1,0,8],
   [5,6,3,8,7,0,4,9,2,1],
   [6,4,1,0,2,9,5,8,7,3],
   [7,3,8,5,0,2,1,6,9,4],
   [8,7,9,6,1,3,0,5,4,2],
   [9,2,5,7,6,1,8,4,3,0]]
def b2 : List (List Nat) := [
   [0,1,2,3,4,5,6,7,8,9],
   [2,8,3,6,1,9,7,4,0,5],
   [1,9,5,7,0,4,8,6,3,2],
   [4,2,0,8,5,6,3,9,1,7],
   [3,7,1,4,2,8,0,5,9,6],
   [6,4,9,0,3,7,2,8,5,1],
   [7,3,6,9,8,1,5,2,4,0],
   [8,5,7,1,6,3,9,0,2,4],
   [9,0,4,5,7,2,1,3,6,8],
   [5,6,8,2,9,0,4,1,7,3]]

theorem sampleLegal :
    latin a labels = true ∧ latin a2 labels = true ∧
    latin b [0,2,1,4,3,6,7,8,9,5] = true ∧
    latin b2 [0,2,1,4,3,6,7,8,9,5] = true ∧
    latin c [0,3,4,1,2,7,5,9,6,8] = true := by decide

theorem equalCoverage :
    pairs a b = 91 ∧ pairs a2 b = 91 ∧
    pairs a c = 91 ∧ pairs a2 c = 91 ∧ pairs b c = 87 ∧
    pairs a2 b2 = 90 ∧ pairs b2 c = 88 := by decide

#print axioms fewerChoices
#print axioms sampleLegal
#print axioms equalCoverage
#print axioms labelLoss
#print axioms conditionalBound
#print axioms soleChange
#print axioms onlyReturn
end Transit51
