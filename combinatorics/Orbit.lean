/- Reindexing the nine nonzero symbols while fixing both borders.
   The inverse laws express that p and g are permutations. -/
namespace Orbit

variable {α : Type} (p g pinv ginv : α → α) (zero : α)

def row (r : α) := ginv (p (g r))

theorem firstColumn (r : α) (inv : ∀ x, g (ginv x) = x) :
    g (row p g ginv r) = p (g r) := inv _

theorem origin (hz : g zero = zero) (hp : p zero = zero)
    (hi : ginv zero = zero) : row p g ginv zero = zero := by
  unfold row
  rw [hz, hp, hi]

theorem inverseRow (r : α) (h : ∀ x, g (ginv x) = x)
    (k : ∀ x, ginv (g x) = x) (m : ∀ x, pinv (p x) = x) :
    row pinv g ginv (row p g ginv r) = r := by
  unfold row
  rw [h, m, k]

theorem collisions (x y : α) (m : ∀ z, pinv (p z) = z) :
    p x = p y ↔ x = y := by
  constructor
  · intro h
    exact (m x).symm.trans ((congrArg pinv h).trans (m y))
  · exact congrArg p

theorem simultaneous (r : α) (commute : ∀ x, p (g x) = g (p x))
    (h : ∀ x, ginv (g x) = x) : row p g ginv r = p r := by
  unfold row
  rw [commute, h]

#print axioms firstColumn
#print axioms origin
#print axioms inverseRow
#print axioms collisions
#print axioms simultaneous
end Orbit
