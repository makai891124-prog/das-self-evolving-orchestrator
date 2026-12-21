/- Axiom-free conditional forgetting and separability. The arithmetic
interpreter and the finite graph search remain external obligations. -/
namespace Retention

variable {X Y : Type}

def advance (choose : Y → Y → Bool) (combine : X → X → X)
    (s r : X × Y) : X × Y :=
  (if choose r.2 s.2 then r.1 else combine s.1 r.1, r.2)

def trace (choose : Y → Y → Bool) (combine : X → X → X)
    (s : X × Y) : List (X × Y) → List X
  | [] => []
  | h :: t =>
    let u := advance choose combine s h
    u.1 :: trace choose combine u t

theorem synchronize (choose : Y → Y → Bool) (combine : X → X → X)
    (s u v : X × Y) (h : choose v.2 u.2 = true) :
    advance choose combine (advance choose combine s u) v = v := by
  unfold advance
  rw [h, ite_eq_left rfl]

theorem forget (choose : Y → Y → Bool) (combine : X → X → X)
    (s r u v : X × Y) (h : choose v.2 u.2 = true) (xs : List (X × Y)) :
    trace choose combine (advance choose combine s u) (v :: xs) =
    trace choose combine (advance choose combine r u) (v :: xs) := by
  rw [trace, trace, synchronize choose combine s u v h,
      synchronize choose combine r u v h]

theorem noDecoder {W M N A : Type} (early : W → M) (late : W → N)
    (ok : W → A → Prop) (i j : W)
    (h : early i = early j) (k : late i = late j)
    (apart : ∀ a, ok i a → ok j a → False) :
    ¬ ∃ f : M → N → A, ∀ w, ok w (f (early w) (late w)) := by
  intro hf
  obtain ⟨f, good⟩ := hf
  have left := good i
  rw [h,k] at left
  exact apart _ left (good j)

#print axioms synchronize
#print axioms forget
#print axioms noDecoder

end Retention
