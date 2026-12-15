import ZeroAxiomRing

/-!
# Autonomous Neuro-Symbolic Zero-Axiom (`[]`) Theorem Library (`DiscoveredTheorems.lean`)

34 universally quantified (`∀`) mathematical theorems across 6 portfolio families,
synthesized after Python counterexample falsification and certified by `leanchecker --fresh`
with **100% literal zero axioms (`[]`)** (`packages = []`, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorry`, zero `native_decide`).
-/

namespace DASDiscovered

/-- Constructive integer Hamilton quaternion `w + x i + y j + z k`. -/
structure QuatZ where
  w : Int
  x : Int
  y : Int
  z : Int

theorem QuatZ.ext {a b : QuatZ}
    (hw : a.w = b.w) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b
  dsimp at hw hx hy hz
  subst hw; subst hx; subst hy; subst hz
  rfl

def quatConj (q : QuatZ) : QuatZ :=
  ⟨q.w, -q.x, -q.y, -q.z⟩

def quatMul (p q : QuatZ) : QuatZ :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

def quatNormSq (q : QuatZ) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

/-- Constructive 3D integer vector for SVD null-space orthogonal projection geometry. -/
structure Vec3Z where
  x : Int
  y : Int
  z : Int

theorem Vec3Z.ext {a b : Vec3Z} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b
  dsimp at hx hy hz
  subst hx; subst hy; subst hz
  rfl

def vec3Dot (a b : Vec3Z) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

def vec3OrthProjNum (u v : Vec3Z) : Vec3Z :=
  let uu := vec3Dot u u
  let uv := vec3Dot u v
  ⟨uu * v.x - uv * u.x, uu * v.y - uv * u.y, uu * v.z - uv * u.z⟩

/-- Constructive Z_2 (`Bool` XOR) simplicial Čech coboundary operators on arbitrary vertex types `V`. -/
def z2Delta0 {V : Type} (phi : V → Bool) (u v : V) : Bool :=
  xor (phi u) (phi v)

def z2Delta1 {V : Type} (omega : V → V → Bool) (u v w : V) : Bool :=
  xor (xor (omega u v) (omega v w)) (omega w u)

def z2Gauge {V : Type} (omega : V → V → Bool) (phi : V → Bool) (u v : V) : Bool :=
  xor (omega u v) (z2Delta0 phi u v)

/-- Constructive reversible symplectic Tensegrity/RevNet layer operators (`O(1)` activation memory). -/
def sympStep (f : Int → Int) (st : Int × Int) : Int × Int :=
  (st.2 + f st.1, st.1)

def sympInvStep (f : Int → Int) (st : Int × Int) : Int × Int :=
  (st.2, st.1 - f st.2)

def sympRunFwd : List (Int → Int) → (Int × Int) → (Int × Int)
  | [], st => st
  | f :: fs, st => sympRunFwd fs (sympStep f st)

def sympRunBwd : List (Int → Int) → (Int × Int) → (Int × Int)
  | [], st => st
  | f :: fs, st => sympInvStep f (sympRunBwd fs st)

/-- Recursive arithmetic & Fibonacci sequences for constructive inductive proofs. -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

def oddPrefixSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddPrefixSum n + (2 * n + 1)

def sqSixSum : Nat → Nat
  | 0 => 0
  | n + 1 => sqSixSum n + 6 * (n + 1) * (n + 1)

def cubePrefixSum : Nat → Nat
  | 0 => 0
  | n + 1 => cubePrefixSum n + (n + 1) * (n + 1) * (n + 1)

def fibZ : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fibZ (n + 1) + fibZ n

def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => -(negOnePow n)

theorem thm01_ennola_su3_steinberg_sign (q : Int) :
    -((-q) * (-q) * (-q)) = q * q * q :=
  DASZeroAxiom.mpoly_eq [q] (.neg (.mul (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.var 0)))) (.mul (.mul (.var 0) (.var 0)) (.var 0)) rfl

theorem thm02_ennola_su3_cuspidal_degree (q : Int) :
    (-q) * ((-q) - 1) = q * (q + 1) :=
  DASZeroAxiom.mpoly_eq [q] (.mul (.neg (.var 0)) (.sub (.neg (.var 0)) (.const 1))) (.mul (.var 0) (.add (.var 0) (.const 1))) rfl

theorem thm03_ennola_su3_principal_degree (q : Int) :
    -(((-q) - 1) * ((-q) * (-q) + (-q) + 1)) = (q + 1) * (q * q - q + 1) :=
  DASZeroAxiom.mpoly_eq [q] (.neg (.mul (.sub (.neg (.var 0)) (.const 1)) (.add (.add (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.var 0))) (.const 1)))) (.mul (.add (.var 0) (.const 1)) (.add (.sub (.mul (.var 0) (.var 0)) (.var 0)) (.const 1))) rfl

theorem thm04_mk_schoenberg_gram_det_shift (u : Nat) :
    4 * (u + 3) * (u + 1) = 4 * (u * u) + 16 * u + 12 :=
  DASZeroAxiom.nat_mpoly_eq [u] (.mul (.mul (.const 4) (.add (.var 0) (.const 3))) (.add (.var 0) (.const 1))) (.add (.add (.mul (.const 4) (.mul (.var 0) (.var 0))) (.mul (.const 16) (.var 0))) (.const 12)) rfl

theorem thm05_projective_plane_flag_factorization (q : Nat) :
    (q * q + q + 1) * (q + 1) = q * q * q + 2 * (q * q) + 2 * q + 1 :=
  DASZeroAxiom.nat_mpoly_eq [q] (.mul (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.const 1)) (.add (.var 0) (.const 1))) (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 0)))) (.mul (.const 2) (.var 0))) (.const 1)) rfl

theorem thm06_abel_summation_by_parts_two_step (f0 f1 g0 g1 g2 : Int) :
    f0 * (g1 - g0) + f1 * (g2 - g1) = (f1 * g2 - f0 * g0) - (f1 - f0) * g1 :=
  DASZeroAxiom.mpoly_eq [f0, f1, g0, g1, g2] (.add (.mul (.var 0) (.sub (.var 3) (.var 2))) (.mul (.var 1) (.sub (.var 4) (.var 3)))) (.sub (.sub (.mul (.var 1) (.var 4)) (.mul (.var 0) (.var 2))) (.mul (.sub (.var 1) (.var 0)) (.var 3))) rfl

theorem thm07_diamond_mk_mobius_total_cancellation (k : Int) :
    1 + k * (-1) + (k - 1) = (0 : Int) :=
  DASZeroAxiom.mpoly_eq [k] (.add (.add (.const 1) (.mul (.var 0) (.const (-1 : Int)))) (.sub (.var 0) (.const 1))) (.const 0) rfl

theorem thm08_ep2_mobius_character_isolation (d c0 c1 p : Int) :
    (d + c0 + p * c1) - ((d + c0) + p * (d + c1)) + p * d = (0 : Int) :=
  DASZeroAxiom.mpoly_eq [d, c0, c1, p] (.add (.sub (.add (.add (.var 0) (.var 1)) (.mul (.var 3) (.var 2))) (.add (.add (.var 0) (.var 1)) (.mul (.var 3) (.add (.var 0) (.var 2))))) (.mul (.var 3) (.var 0))) (.const 0) rfl

theorem thm09_boolean_cube_b3_annihilates_quadratics (a b c : Int) :
    a - 3 * (a + b + c) + 3 * (a + 2 * b + 4 * c) - (a + 3 * b + 9 * c) = (0 : Int) :=
  DASZeroAxiom.mpoly_eq [a, b, c] (.sub (.add (.sub (.var 0) (.mul (.const 3) (.add (.add (.var 0) (.var 1)) (.var 2)))) (.mul (.const 3) (.add (.add (.var 0) (.mul (.const 2) (.var 1))) (.mul (.const 4) (.var 2))))) (.add (.add (.var 0) (.mul (.const 3) (.var 1))) (.mul (.const 9) (.var 2)))) (.const 0) rfl

theorem thm10_boolean_cube_b4_annihilates_cubics (a b c d : Int) :
    a - 4 * (a + b + c + d) + 6 * (a + 2 * b + 4 * c + 8 * d) - 4 * (a + 3 * b + 9 * c + 27 * d) + (a + 4 * b + 16 * c + 64 * d) = (0 : Int) :=
  DASZeroAxiom.mpoly_eq [a, b, c, d] (.add (.sub (.add (.sub (.var 0) (.mul (.const 4) (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)))) (.mul (.const 6) (.add (.add (.add (.var 0) (.mul (.const 2) (.var 1))) (.mul (.const 4) (.var 2))) (.mul (.const 8) (.var 3))))) (.mul (.const 4) (.add (.add (.add (.var 0) (.mul (.const 3) (.var 1))) (.mul (.const 9) (.var 2))) (.mul (.const 27) (.var 3))))) (.add (.add (.add (.var 0) (.mul (.const 4) (.var 1))) (.mul (.const 16) (.var 2))) (.mul (.const 64) (.var 3)))) (.const 0) rfl

theorem thm11_hall_rota_pg2q_subspace_mobius_zero (q : Int) :
    1 - (q * q + q + 1) + (q * q + q + 1) * q - q * q * q = (0 : Int) :=
  DASZeroAxiom.mpoly_eq [q] (.sub (.add (.sub (.const 1) (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.const 1))) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.const 1)) (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.const 0) rfl

theorem thm12_hall_rota_pg3q_subspace_mobius_zero (q : Int) :
    1 - (q * q * q + q * q + q + 1) + ((q * q + 1) * (q * q + q + 1)) * q - (q * q * q + q * q + q + 1) * (q * q * q) + (q * q * q) * (q * q * q) = (0 : Int) :=
  DASZeroAxiom.mpoly_eq [q] (.add (.sub (.add (.sub (.const 1) (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.var 0)) (.const 1))) (.mul (.mul (.add (.mul (.var 0) (.var 0)) (.const 1)) (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.const 1))) (.var 0))) (.mul (.add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.var 0)) (.const 1)) (.mul (.mul (.var 0) (.var 0)) (.var 0)))) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.var 0)))) (.const 0) rfl

theorem thm13_quatZ_conj_involutive (q : QuatZ) :
    quatConj (quatConj q) = q := by
  have hneg : ∀ z : Int, -(-z) = z := fun z => DASZeroAxiom.mpoly_eq [z] (.neg (.neg (.var 0))) (.var 0) rfl
  exact QuatZ.ext rfl (hneg q.x) (hneg q.y) (hneg q.z)

theorem thm14_quatZ_conj_anti_automorphism (p q : QuatZ) :
    quatConj (quatMul p q) = quatMul (quatConj q) (quatConj p) :=
  QuatZ.ext (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z] (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.sub (.sub (.sub (.mul (.var 4) (.var 0)) (.mul (.neg (.var 5)) (.neg (.var 1)))) (.mul (.neg (.var 6)) (.neg (.var 2)))) (.mul (.neg (.var 7)) (.neg (.var 3)))) rfl) (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z] (.neg (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6)))) (.sub (.add (.add (.mul (.var 4) (.neg (.var 1))) (.mul (.neg (.var 5)) (.var 0))) (.mul (.neg (.var 6)) (.neg (.var 3)))) (.mul (.neg (.var 7)) (.neg (.var 2)))) rfl) (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z] (.neg (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5)))) (.add (.add (.sub (.mul (.var 4) (.neg (.var 2))) (.mul (.neg (.var 5)) (.neg (.var 3)))) (.mul (.neg (.var 6)) (.var 0))) (.mul (.neg (.var 7)) (.neg (.var 1)))) rfl) (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z] (.neg (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4)))) (.add (.sub (.add (.mul (.var 4) (.neg (.var 3))) (.mul (.neg (.var 5)) (.neg (.var 2)))) (.mul (.neg (.var 6)) (.neg (.var 1)))) (.mul (.neg (.var 7)) (.var 0))) rfl)

theorem thm15_quatZ_mul_associative (p q r : QuatZ) :
    quatMul (quatMul p q) r = quatMul p (quatMul q r) :=
  QuatZ.ext (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z, r.w, r.x, r.y, r.z] (.sub (.sub (.sub (.mul (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.var 8)) (.mul (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.var 9))) (.mul (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.var 10))) (.mul (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.var 11))) (.sub (.sub (.sub (.mul (.var 0) (.sub (.sub (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 9))) (.mul (.var 6) (.var 10))) (.mul (.var 7) (.var 11)))) (.mul (.var 1) (.sub (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.mul (.var 6) (.var 11))) (.mul (.var 7) (.var 10))))) (.mul (.var 2) (.add (.add (.sub (.mul (.var 4) (.var 10)) (.mul (.var 5) (.var 11))) (.mul (.var 6) (.var 8))) (.mul (.var 7) (.var 9))))) (.mul (.var 3) (.add (.sub (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))) (.mul (.var 6) (.var 9))) (.mul (.var 7) (.var 8))))) rfl) (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z, r.w, r.x, r.y, r.z] (.sub (.add (.add (.mul (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.var 9)) (.mul (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.var 8))) (.mul (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.var 11))) (.mul (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.var 10))) (.sub (.add (.add (.mul (.var 0) (.sub (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.mul (.var 6) (.var 11))) (.mul (.var 7) (.var 10)))) (.mul (.var 1) (.sub (.sub (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 9))) (.mul (.var 6) (.var 10))) (.mul (.var 7) (.var 11))))) (.mul (.var 2) (.add (.sub (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))) (.mul (.var 6) (.var 9))) (.mul (.var 7) (.var 8))))) (.mul (.var 3) (.add (.add (.sub (.mul (.var 4) (.var 10)) (.mul (.var 5) (.var 11))) (.mul (.var 6) (.var 8))) (.mul (.var 7) (.var 9))))) rfl) (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z, r.w, r.x, r.y, r.z] (.add (.add (.sub (.mul (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.var 10)) (.mul (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.var 11))) (.mul (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.var 8))) (.mul (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.var 9))) (.add (.add (.sub (.mul (.var 0) (.add (.add (.sub (.mul (.var 4) (.var 10)) (.mul (.var 5) (.var 11))) (.mul (.var 6) (.var 8))) (.mul (.var 7) (.var 9)))) (.mul (.var 1) (.add (.sub (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))) (.mul (.var 6) (.var 9))) (.mul (.var 7) (.var 8))))) (.mul (.var 2) (.sub (.sub (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 9))) (.mul (.var 6) (.var 10))) (.mul (.var 7) (.var 11))))) (.mul (.var 3) (.sub (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.mul (.var 6) (.var 11))) (.mul (.var 7) (.var 10))))) rfl) (DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z, r.w, r.x, r.y, r.z] (.add (.sub (.add (.mul (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.var 11)) (.mul (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.var 10))) (.mul (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.var 9))) (.mul (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.var 8))) (.add (.sub (.add (.mul (.var 0) (.add (.sub (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10))) (.mul (.var 6) (.var 9))) (.mul (.var 7) (.var 8)))) (.mul (.var 1) (.add (.add (.sub (.mul (.var 4) (.var 10)) (.mul (.var 5) (.var 11))) (.mul (.var 6) (.var 8))) (.mul (.var 7) (.var 9))))) (.mul (.var 2) (.sub (.add (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.mul (.var 6) (.var 11))) (.mul (.var 7) (.var 10))))) (.mul (.var 3) (.sub (.sub (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 9))) (.mul (.var 6) (.var 10))) (.mul (.var 7) (.var 11))))) rfl)

theorem thm16_quatZ_euler_four_square_norm_mul (p q : QuatZ) :
    quatNormSq (quatMul p q) = quatNormSq p * quatNormSq q :=
  DASZeroAxiom.mpoly_eq [p.w, p.x, p.y, p.z, q.w, q.x, q.y, q.z] (.add (.add (.add (.mul (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7))) (.sub (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.mul (.var 2) (.var 6))) (.mul (.var 3) (.var 7)))) (.mul (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))) (.sub (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 7))) (.mul (.var 3) (.var 6))))) (.mul (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))) (.add (.add (.sub (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))))) (.mul (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.add (.sub (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))))) (.mul (.add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.mul (.var 3) (.var 3))) (.add (.add (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5))) (.mul (.var 6) (.var 6))) (.mul (.var 7) (.var 7)))) rfl

theorem thm17_quatZ_pure_imag_square_neg_norm (x y z : Int) :
    quatMul ⟨0, x, y, z⟩ ⟨0, x, y, z⟩ = ⟨-(x * x + y * y + z * z), 0, 0, 0⟩ :=
  QuatZ.ext (DASZeroAxiom.mpoly_eq [x, y, z] (.sub (.sub (.sub (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.neg (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))) rfl) (DASZeroAxiom.mpoly_eq [x, y, z] (.sub (.add (.add (.mul (.const 0) (.var 0)) (.mul (.var 0) (.const 0))) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 1))) (.const 0) rfl) (DASZeroAxiom.mpoly_eq [x, y, z] (.add (.add (.sub (.mul (.const 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.const 0))) (.mul (.var 2) (.var 0))) (.const 0) rfl) (DASZeroAxiom.mpoly_eq [x, y, z] (.add (.sub (.add (.mul (.const 0) (.var 2)) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 0))) (.mul (.var 2) (.const 0))) (.const 0) rfl)

theorem thm18_brahmagupta_fibonacci_two_square_mul (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) :=
  DASZeroAxiom.mpoly_eq [a, b, c, d] (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) rfl

theorem thm19_z2_cech_coboundary_sq_zero (V : Type) (phi : V → Bool) (u v w : V) :
    z2Delta1 (z2Delta0 phi) u v w = false := by
  unfold z2Delta1 z2Delta0
  cases phi u <;> cases phi v <;> cases phi w <;> rfl

theorem thm20_z2_plaquette_gauge_invariance (V : Type) (omega : V → V → Bool) (phi : V → Bool) (u v w : V) :
    z2Delta1 (z2Gauge omega phi) u v w = z2Delta1 omega u v w := by
  unfold z2Delta1 z2Gauge z2Delta0
  cases omega u v <;> cases omega v w <;> cases omega w u <;> cases phi u <;> cases phi v <;> cases phi w <;> rfl

theorem thm21_z2_frustrated_plaquette_forbids_global_section
    (V : Type) (omega : V → V → Bool) (u v w : V)
    (hFrust : z2Delta1 omega u v w = true)
    (phi : V → Bool)
    (hSec : omega u v = z2Delta0 phi u v ∧ omega v w = z2Delta0 phi v w ∧ omega w u = z2Delta0 phi w u) : False := by
  rcases hSec with ⟨h1, h2, h3⟩
  unfold z2Delta1 at hFrust
  rw [h1, h2, h3] at hFrust
  have hZero : z2Delta1 (z2Delta0 phi) u v w = false := thm19_z2_cech_coboundary_sq_zero V phi u v w
  unfold z2Delta1 at hZero
  rw [hZero] at hFrust
  exact Bool.noConfusion hFrust

theorem thm22_z2_quad_cycle_coboundary_telescopes (V : Type) (phi : V → Bool) (a b c d : V) :
    xor (xor (xor (z2Delta0 phi a b) (z2Delta0 phi b c)) (z2Delta0 phi c d)) (z2Delta0 phi d a) = false := by
  unfold z2Delta0
  cases phi a <;> cases phi b <;> cases phi c <;> cases phi d <;> rfl

theorem thm23_z2_double_cover_trivializes_mobius_holonomy (b : Bool) :
    xor b b = false := by
  cases b <;> rfl

theorem thm24_stellar_triangle_subdivision_preserves_euler (v e f : Int) :
    (v + 1) - (e + 3) + (f + 2) = v - e + f :=
  DASZeroAxiom.mpoly_eq [v, e, f] (.add (.sub (.add (.var 0) (.const 1)) (.add (.var 1) (.const 3))) (.add (.var 2) (.const 2))) (.add (.sub (.var 0) (.var 1)) (.var 2)) rfl

theorem thm25_symplectic_revnet_single_step_inverse (f : Int → Int) (st : Int × Int) :
    sympInvStep f (sympStep f st) = st := by
  cases st with
  | mk q p =>
    unfold sympStep sympInvStep
    dsimp
    have hp : (p + f q) - f q = p := (fun p fq => DASZeroAxiom.mpoly_eq [p, fq] (.sub (.add (.var 0) (.var 1)) (.var 1)) (.var 0) rfl) p (f q)
    rw [hp]

theorem thm26_symplectic_revnet_multi_layer_exact (fs : List (Int → Int)) : ∀ (st : Int × Int), sympRunBwd fs (sympRunFwd fs st) = st := by
  induction fs with
  | nil =>
    intro st
    rfl
  | cons f rest ih =>
    intro st
    dsimp only [sympRunFwd, sympRunBwd]
    rw [ih (sympStep f st)]
    exact thm25_symplectic_revnet_single_step_inverse f st

theorem thm27_orthogonal_null_projector_dot_zero (u v : Vec3Z) :
    vec3Dot u (vec3OrthProjNum u v) = 0 :=
  DASZeroAxiom.mpoly_eq [u.x, u.y, u.z, v.x, v.y, v.z] (.add (.add (.mul (.var 0) (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 3)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 0)))) (.mul (.var 1) (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 4)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 1))))) (.mul (.var 2) (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 5)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 2))))) (.const 0) rfl

theorem thm28_orthogonal_null_projector_annihilates_basis (u : Vec3Z) :
    vec3OrthProjNum u u = ⟨0, 0, 0⟩ :=
  Vec3Z.ext (DASZeroAxiom.mpoly_eq [u.x, u.y, u.z] (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 0)) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 0))) (.const 0) rfl) (DASZeroAxiom.mpoly_eq [u.x, u.y, u.z] (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 1)) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 1))) (.const 0) rfl) (DASZeroAxiom.mpoly_eq [u.x, u.y, u.z] (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 2)) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 2))) (.const 0) rfl)

theorem thm29_orthogonal_gram_pythagorean_split (u v : Vec3Z) :
    vec3Dot (vec3OrthProjNum u v) (vec3OrthProjNum u v) + (vec3Dot u v) * (vec3Dot u v) * (vec3Dot u u) =
    (vec3Dot u u) * (vec3Dot u u) * (vec3Dot v v) :=
  DASZeroAxiom.mpoly_eq [u.x, u.y, u.z, v.x, v.y, v.z] (.add (.add (.add (.mul (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 3)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 0))) (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 3)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 0)))) (.mul (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 4)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 1))) (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 4)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 1))))) (.mul (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 5)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 2))) (.sub (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 5)) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 2))))) (.mul (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))))) (.mul (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))) (.add (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))) (.mul (.var 5) (.var 5)))) rfl

theorem thm30_gauss_triangular_sum_twice (n : Nat) :
    2 * triSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [triSum]
    rw [Nat.mul_add 2 (triSum k) (k + 1), ih]
    exact DASZeroAxiom.nat_mpoly_eq [k] (.add (.mul (.var 0) (.add (.var 0) (.const 1))) (.mul (.const 2) (.add (.var 0) (.const 1)))) (.mul (.add (.var 0) (.const 1)) (.add (.add (.var 0) (.const 1)) (.const 1))) rfl

theorem thm31_odd_prefix_sum_eq_square (n : Nat) :
    oddPrefixSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [oddPrefixSum]
    rw [ih]
    exact DASZeroAxiom.nat_mpoly_eq [k] (.add (.mul (.var 0) (.var 0)) (.add (.mul (.const 2) (.var 0)) (.const 1))) (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) rfl

theorem thm32_faulhaber_sum_of_squares_six (n : Nat) :
    sqSixSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sqSixSum]
    rw [ih]
    exact DASZeroAxiom.nat_mpoly_eq [k] (.add (.mul (.mul (.var 0) (.add (.var 0) (.const 1))) (.add (.mul (.const 2) (.var 0)) (.const 1))) (.mul (.mul (.const 6) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1)))) (.mul (.mul (.add (.var 0) (.const 1)) (.add (.add (.var 0) (.const 1)) (.const 1))) (.add (.mul (.const 2) (.add (.var 0) (.const 1))) (.const 1))) rfl

theorem thm33_nicomachus_sum_of_cubes_four (n : Nat) :
    4 * cubePrefixSum n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [cubePrefixSum]
    rw [Nat.mul_add 4 (cubePrefixSum k) ((k + 1) * (k + 1) * (k + 1)), ih]
    exact DASZeroAxiom.nat_mpoly_eq [k] (.add (.mul (.mul (.var 0) (.add (.var 0) (.const 1))) (.mul (.var 0) (.add (.var 0) (.const 1)))) (.mul (.const 4) (.mul (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1))) (.add (.var 0) (.const 1))))) (.mul (.mul (.add (.var 0) (.const 1)) (.add (.add (.var 0) (.const 1)) (.const 1))) (.mul (.add (.var 0) (.const 1)) (.add (.add (.var 0) (.const 1)) (.const 1)))) rfl

theorem thm34_cassini_fibonacci_determinant (n : Nat) :
    fibZ (n + 2) * fibZ n - fibZ (n + 1) * fibZ (n + 1) = negOnePow (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ((fibZ (k + 2) + fibZ (k + 1)) * fibZ (k + 1) - fibZ (k + 2) * fibZ (k + 2)) = -(negOnePow (k + 1))
    rw [← ih]
    dsimp only [fibZ]
    exact (fun a b => DASZeroAxiom.mpoly_eq [a, b] (.sub (.mul (.add (.add (.var 1) (.var 0)) (.var 1)) (.var 1)) (.mul (.add (.var 1) (.var 0)) (.add (.var 1) (.var 0)))) (.neg (.sub (.mul (.add (.var 1) (.var 0)) (.var 0)) (.mul (.var 1) (.var 1)))) rfl) (fibZ k) (fibZ (k + 1))

end DASDiscovered
