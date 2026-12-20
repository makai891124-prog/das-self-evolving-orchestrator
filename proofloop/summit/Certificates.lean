-- Finite certificates only. The order of each listed edge matters for its label.
namespace Summit
def incident (v : Nat) (xs : List ((Nat × Nat) × Nat)) : Nat :=
  (xs.map fun ((a,b),w) => if v == a || v == b then w else 0).sum

def check (n : Nat) (edges : List (Nat × Nat)) (weights : List Nat) : Bool :=
  weights.length == edges.length &&
  ((List.range edges.length).all fun i => weights.contains (i+1)) &&
  (edges.all fun (a,b) => a < b && b < n) &&
  edges.eraseDups.length == edges.length &&
  let sums := (List.range n).map fun v => incident v (edges.zip weights)
  sums.eraseDups.length == n

theorem new_8_2 : check 8 [(0, 1), (0, 5), (1, 2), (2, 3), (2, 4), (5, 6), (5, 7)] [3, 4, 7, 2, 5, 1, 6] = true := by decide
#print axioms new_8_2

theorem new_8_6 : check 8 [(0, 1), (0, 4), (0, 7), (1, 2), (2, 3), (4, 5), (5, 6)] [7, 2, 4, 3, 5, 1, 6] = true := by decide
#print axioms new_8_6

theorem new_9_24 : check 9 [(0, 1), (0, 4), (0, 8), (1, 2), (2, 3), (4, 5), (4, 6), (4, 7)] [4, 6, 5, 7, 2, 3, 1, 8] = true := by decide
#print axioms new_9_24

theorem new_10_8 : check 10 [(0, 1), (0, 6), (1, 2), (1, 5), (2, 3), (3, 4), (6, 7), (6, 9), (7, 8)] [8, 7, 6, 5, 2, 4, 9, 1, 3] = true := by decide
#print axioms new_10_8

theorem new_10_14 : check 10 [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (5, 6), (5, 8), (6, 7), (8, 9)] [6, 4, 5, 9, 8, 1, 7, 3, 2] = true := by decide
#print axioms new_10_14

theorem new_10_56 : check 10 [(0, 1), (0, 6), (0, 8), (0, 9), (1, 2), (1, 4), (1, 5), (2, 3), (6, 7)] [9, 5, 7, 2, 8, 6, 4, 1, 3] = true := by decide
#print axioms new_10_56

theorem oldShuffle_11_1 : check 11 [(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8), (8, 9), (8, 10)] [3, 10, 9, 8, 1, 4, 6, 5, 7, 2] = true := by decide
#print axioms oldShuffle_11_1

theorem oldShuffle_11_2 : check 11 [(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8), (7, 10), (8, 9)] [5, 2, 7, 3, 10, 8, 4, 6, 1, 9] = true := by decide
#print axioms oldShuffle_11_2

theorem new_11_24 : check 11 [(0, 1), (0, 6), (1, 2), (2, 3), (2, 5), (3, 4), (6, 7), (6, 10), (7, 8), (8, 9)] [3, 8, 5, 4, 10, 2, 7, 1, 6, 9] = true := by decide
#print axioms new_11_24

theorem new_11_38 : check 11 [(0, 1), (0, 6), (1, 2), (1, 5), (2, 3), (3, 4), (6, 7), (7, 8), (7, 9), (7, 10)] [5, 7, 1, 10, 4, 9, 8, 3, 6, 2] = true := by decide
#print axioms new_11_38

theorem new_11_59 : check 11 [(0, 1), (0, 5), (0, 10), (1, 2), (2, 3), (3, 4), (5, 6), (5, 8), (5, 9), (6, 7)] [10, 7, 4, 8, 5, 6, 2, 1, 9, 3] = true := by decide
#print axioms new_11_59

theorem new_11_64 : check 11 [(0, 1), (0, 5), (0, 8), (0, 10), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (8, 9)] [8, 3, 6, 1, 4, 2, 9, 5, 10, 7] = true := by decide
#print axioms new_11_64

theorem new_11_90 : check 11 [(0, 1), (0, 8), (1, 2), (1, 5), (2, 3), (2, 4), (5, 6), (5, 7), (8, 9), (9, 10)] [4, 6, 5, 3, 2, 8, 9, 1, 10, 7] = true := by decide
#print axioms new_11_90

theorem new_11_103 : check 11 [(0, 1), (0, 6), (0, 10), (1, 2), (1, 5), (2, 3), (2, 4), (6, 7), (6, 9), (7, 8)] [3, 4, 7, 2, 10, 9, 1, 6, 8, 5] = true := by decide
#print axioms new_11_103

theorem new_11_125 : check 11 [(0, 1), (0, 5), (0, 10), (1, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 8), (5, 9)] [8, 2, 4, 7, 1, 5, 10, 3, 9, 6] = true := by decide
#print axioms new_11_125

theorem new_11_180 : check 11 [(0, 1), (0, 4), (0, 7), (0, 10), (1, 2), (2, 3), (4, 5), (5, 6), (7, 8), (7, 9)] [9, 5, 8, 10, 7, 4, 2, 6, 1, 3] = true := by decide
#print axioms new_11_180

theorem new_12_21 : check 12 [(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (7, 8), (7, 10), (7, 11), (8, 9)] [5, 9, 7, 6, 3, 2, 8, 10, 4, 1, 11] = true := by decide
#print axioms new_12_21

theorem new_12_26 : check 12 [(0, 1), (0, 6), (0, 11), (1, 2), (2, 3), (3, 4), (4, 5), (6, 7), (6, 10), (7, 8), (8, 9)] [7, 11, 10, 9, 8, 6, 5, 3, 1, 4, 2] = true := by decide
#print axioms new_12_26

theorem new_12_36 : check 12 [(0, 1), (0, 7), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (7, 8), (8, 9), (8, 10), (8, 11)] [2, 5, 7, 6, 11, 1, 3, 9, 4, 8, 10] = true := by decide
#print axioms new_12_36

theorem new_12_41 : check 12 [(0, 1), (0, 7), (1, 2), (2, 3), (2, 6), (3, 4), (3, 5), (7, 8), (8, 9), (8, 11), (9, 10)] [10, 9, 8, 2, 11, 5, 1, 6, 3, 4, 7] = true := by decide
#print axioms new_12_41

theorem new_12_49 : check 12 [(0, 1), (0, 7), (1, 2), (1, 6), (2, 3), (3, 4), (3, 5), (7, 8), (8, 9), (8, 11), (9, 10)] [11, 9, 2, 5, 1, 6, 4, 3, 10, 8, 7] = true := by decide
#print axioms new_12_49

theorem new_12_57 : check 12 [(0, 1), (0, 6), (1, 2), (2, 3), (3, 4), (3, 5), (6, 7), (7, 8), (7, 10), (7, 11), (8, 9)] [9, 8, 7, 1, 5, 3, 2, 10, 11, 6, 4] = true := by decide
#print axioms new_12_57

theorem new_12_67 : check 12 [(0, 1), (0, 6), (0, 11), (1, 2), (2, 3), (3, 4), (3, 5), (6, 7), (7, 8), (7, 9), (7, 10)] [5, 11, 4, 8, 9, 2, 3, 10, 7, 1, 6] = true := by decide
#print axioms new_12_67

theorem new_12_70 : check 12 [(0, 1), (0, 6), (0, 11), (1, 2), (2, 3), (3, 4), (3, 5), (6, 7), (6, 10), (7, 8), (7, 9)] [11, 4, 3, 9, 1, 7, 6, 10, 2, 8, 5] = true := by decide
#print axioms new_12_70

theorem new_12_83 : check 12 [(0, 1), (0, 8), (1, 2), (2, 3), (2, 5), (2, 7), (3, 4), (5, 6), (8, 9), (9, 10), (10, 11)] [5, 7, 4, 8, 11, 2, 10, 3, 9, 6, 1] = true := by decide
#print axioms new_12_83

theorem new_12_116 : check 12 [(0, 1), (0, 6), (0, 11), (1, 2), (2, 3), (2, 5), (3, 4), (6, 7), (6, 10), (7, 8), (8, 9)] [9, 10, 1, 3, 7, 11, 8, 2, 6, 5, 4] = true := by decide
#print axioms new_12_116

theorem new_12_176 : check 12 [(0, 1), (0, 6), (0, 10), (0, 11), (1, 2), (1, 5), (2, 3), (3, 4), (6, 7), (6, 9), (7, 8)] [11, 4, 8, 2, 7, 10, 5, 1, 6, 3, 9] = true := by decide
#print axioms new_12_176

theorem new_12_183 : check 12 [(0, 1), (0, 5), (0, 9), (0, 11), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (9, 10)] [11, 4, 10, 5, 6, 9, 2, 8, 1, 7, 3] = true := by decide
#print axioms new_12_183

theorem new_12_186 : check 12 [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (5, 6), (5, 11), (6, 7), (6, 8), (6, 9), (6, 10)] [10, 6, 5, 3, 9, 8, 7, 4, 11, 2, 1] = true := by decide
#print axioms new_12_186

theorem new_12_205 : check 12 [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (5, 6), (5, 8), (5, 10), (5, 11), (6, 7), (8, 9)] [9, 5, 4, 8, 2, 7, 10, 6, 3, 1, 11] = true := by decide
#print axioms new_12_205

theorem new_12_209 : check 12 [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (5, 6), (5, 8), (5, 9), (5, 10), (5, 11), (6, 7)] [5, 7, 10, 4, 3, 8, 1, 11, 6, 9, 2] = true := by decide
#print axioms new_12_209

theorem oldShuffle_12_220 : check 12 [(0, 1), (0, 5), (0, 8), (0, 10), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (8, 9), (10, 11)] [9, 3, 8, 5, 10, 7, 1, 2, 11, 6, 4] = true := by decide
#print axioms oldShuffle_12_220

theorem new_12_222 : check 12 [(0, 1), (0, 5), (0, 8), (0, 9), (0, 10), (0, 11), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7)] [9, 1, 10, 4, 2, 8, 11, 7, 5, 6, 3] = true := by decide
#print axioms new_12_222

theorem new_12_234 : check 12 [(0, 1), (0, 7), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (7, 8), (7, 11), (8, 9), (8, 10)] [11, 2, 3, 6, 10, 5, 4, 8, 9, 7, 1] = true := by decide
#print axioms new_12_234

theorem new_12_374 : check 12 [(0, 1), (0, 5), (0, 8), (0, 11), (1, 2), (2, 3), (2, 4), (5, 6), (5, 7), (8, 9), (8, 10)] [1, 9, 2, 6, 11, 5, 8, 4, 7, 3, 10] = true := by decide
#print axioms new_12_374

theorem new_12_496 : check 12 [(0, 1), (0, 4), (0, 6), (0, 8), (0, 10), (1, 2), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)] [9, 4, 10, 7, 8, 3, 11, 5, 6, 1, 2] = true := by decide
#print axioms new_12_496

theorem new_12_497 : check 12 [(0, 1), (0, 4), (0, 6), (0, 8), (0, 10), (0, 11), (1, 2), (2, 3), (4, 5), (6, 7), (8, 9)] [9, 2, 5, 7, 4, 6, 8, 1, 10, 3, 11] = true := by decide
#print axioms new_12_497

theorem new_12_522 : check 12 [(0, 1), (0, 6), (0, 8), (0, 9), (0, 10), (0, 11), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7)] [9, 7, 5, 1, 11, 4, 6, 8, 10, 3, 2] = true := by decide
#print axioms new_12_522

theorem new_12_545 : check 12 [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (1, 2), (3, 4), (5, 6), (7, 8), (9, 10)] [8, 3, 6, 7, 4, 9, 5, 1, 2, 10, 11] = true := by decide
#print axioms new_12_545

end Summit
