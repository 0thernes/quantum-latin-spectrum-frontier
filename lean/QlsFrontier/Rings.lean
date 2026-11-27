module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Exact Algebraic Rings for Quantum Latin Squares (`QlsFrontier.Rings`)

Zero-Mathlib exact ring arithmetic for:
1. `ZSqrt d` ($\mathbb{Z}[\sqrt{d}]$): used for `MCISQLS(8)` ($d=2$), `POA(5)` ($d=5$),
   and `MCISQLS(9)` ($d=5$).
2. `ZBiQuad` ($\mathbb{Z}[\sqrt{6}, \sqrt{10}]$ with basis $\{1, \sqrt{6}, \sqrt{10}, \sqrt{15}\}$):
   used for exact sparse `QLS(5, 25)` scaled by $2\sqrt{6}$.
3. `Zeta6` ($\mathbb{Z}[\eta_6]$ with $\eta_6^2 = \eta_6 - 1$): used for Petrescu's
   Butson Hadamard matrix $P_7(0) = BH(7, 6)$ and `QLS(7, 45)`.
4. `CommRingOps`: minimal typeclass-free structure supporting general theorems over
   any commutative ring / field (such as `ISQLS(4)` impossibility and `MCISQLS`
   direct-product & group-covariant reductions).
-/

namespace QlsFrontier
@[expose] public section

/-- Exact quadratic integer ring $\mathbb{Z}[\sqrt{d}]$ represented as `a + b * √d`. -/
public structure ZSqrt (d : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt

public def zero {d : Int} : ZSqrt d := ⟨0, 0⟩
public def one {d : Int} : ZSqrt d := ⟨1, 0⟩
public def ofInt {d : Int} (n : Int) : ZSqrt d := ⟨n, 0⟩
public def neg {d : Int} (x : ZSqrt d) : ZSqrt d := ⟨-x.a, -x.b⟩
public def add {d : Int} (x y : ZSqrt d) : ZSqrt d := ⟨x.a + y.a, x.b + y.b⟩
public def sub {d : Int} (x y : ZSqrt d) : ZSqrt d := ⟨x.a - y.a, x.b - y.b⟩
public def mul {d : Int} (x y : ZSqrt d) : ZSqrt d :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩

public instance {d : Int} : Zero (ZSqrt d) := ⟨zero⟩
public instance {d : Int} : One (ZSqrt d) := ⟨one⟩
public instance {d : Int} : Neg (ZSqrt d) := ⟨neg⟩
public instance {d : Int} : Add (ZSqrt d) := ⟨add⟩
public instance {d : Int} : Sub (ZSqrt d) := ⟨sub⟩
public instance {d : Int} : Mul (ZSqrt d) := ⟨mul⟩

public def dot {d : Int} (u v : List (ZSqrt d)) : ZSqrt d :=
  (u.zip v).foldl (fun acc (x, y) => acc + x * y) zero

/-- Two vectors over $\mathbb{Z}[\sqrt{d}]$ are collinear over $\mathbb{Q}(\sqrt{d})$ iff
    every 2x2 minor vanishes: `u_i * v_j = u_j * v_i`. -/
public def proportional {d : Int} (u v : List (ZSqrt d)) : Bool :=
  let pairs := u.zip v
  pairs.all fun (ui, vi) =>
    pairs.all fun (uj, vj) =>
      ui * vj == uj * vi

end ZSqrt

/-- Exact biquadratic ring $\mathbb{Z}[\sqrt{6}, \sqrt{10}]$ with basis
    `c0 + c6*√6 + c10*√10 + c15*√15`, where `√6 * √10 = 2√15`, `√6 * √15 = 3√10`,
    `√10 * √15 = 5√6`. -/
public structure ZBiQuad where
  c0 : Int
  c6 : Int
  c10 : Int
  c15 : Int
  deriving DecidableEq, Repr

namespace ZBiQuad

public def zero : ZBiQuad := ⟨0, 0, 0, 0⟩
public def ofInt (n : Int) : ZBiQuad := ⟨n, 0, 0, 0⟩
public def neg (x : ZBiQuad) : ZBiQuad := ⟨-x.c0, -x.c6, -x.c10, -x.c15⟩
public def add (x y : ZBiQuad) : ZBiQuad :=
  ⟨x.c0 + y.c0, x.c6 + y.c6, x.c10 + y.c10, x.c15 + y.c15⟩
public def mul (x y : ZBiQuad) : ZBiQuad :=
  ⟨ x.c0 * y.c0 + 6 * x.c6 * y.c6 + 10 * x.c10 * y.c10 + 15 * x.c15 * y.c15,
    x.c0 * y.c6 + x.c6 * y.c0 + 5 * (x.c10 * y.c15 + x.c15 * y.c10),
    x.c0 * y.c10 + x.c10 * y.c0 + 3 * (x.c6 * y.c15 + x.c15 * y.c6),
    x.c0 * y.c15 + x.c15 * y.c0 + 2 * (x.c6 * y.c10 + x.c10 * y.c6) ⟩

public instance : Zero ZBiQuad := ⟨zero⟩
public instance : Neg ZBiQuad := ⟨neg⟩
public instance : Add ZBiQuad := ⟨add⟩
public instance : Mul ZBiQuad := ⟨mul⟩

public def dot (u v : List ZBiQuad) : ZBiQuad :=
  (u.zip v).foldl (fun acc (x, y) => acc + x * y) zero

public def proportional (u v : List ZBiQuad) : Bool :=
  let pairs := u.zip v
  pairs.all fun (ui, vi) =>
    pairs.all fun (uj, vj) =>
      ui * vj == uj * vi

end ZBiQuad

/-- Exact Eisenstein cyclotomic ring $\mathbb{Z}[\eta_6]$ where $\eta_6 = e^{i\pi/3}$
    satisfies $\eta_6^2 = \eta_6 - 1$ and $\overline{\eta_6} = 1 - \eta_6$. -/
public structure Zeta6 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Zeta6

public def zero : Zeta6 := ⟨0, 0⟩
public def one : Zeta6 := ⟨1, 0⟩
public def eta : Zeta6 := ⟨0, 1⟩
public def add (x y : Zeta6) : Zeta6 := ⟨x.a + y.a, x.b + y.b⟩
public def neg (x : Zeta6) : Zeta6 := ⟨-x.a, -x.b⟩
public def mul (x y : Zeta6) : Zeta6 :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
public def conj (x : Zeta6) : Zeta6 := ⟨x.a + x.b, -x.b⟩

public instance : Zero Zeta6 := ⟨zero⟩
public instance : One Zeta6 := ⟨one⟩
public instance : Add Zeta6 := ⟨add⟩
public instance : Neg Zeta6 := ⟨neg⟩
public instance : Mul Zeta6 := ⟨mul⟩

public def powMod6 (k : Nat) : Zeta6 :=
  match k % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩

public def hermDot (u v : List Zeta6) : Zeta6 :=
  (u.zip v).foldl (fun acc (x, y) => acc + x.conj * y) zero

public def proportional (u v : List Zeta6) : Bool :=
  let pairs := u.zip v
  pairs.all fun (ui, vi) =>
    pairs.all fun (uj, vj) =>
      ui * vj == uj * vi

end Zeta6

/-- Exact integer vector dot product and exact projective proportionality (all 2x2 minors = 0). -/
public def intDot (u v : List Int) : Int :=
  (u.zip v).foldl (fun acc (x, y) => acc + x * y) 0

public def intProportional (u v : List Int) : Bool :=
  let pairs := u.zip v
  pairs.all fun (ui, vi) =>
    pairs.all fun (uj, vj) =>
      ui * vj == uj * vi

/-- Minimal exact Hermitian/real inner-product ring axiomatization for general
    order-independent theorems (e.g. `ISQLS(4)` impossibility, Dual-Punctured Odd-Order,
    Group-Translation Covariant `MCISQLS`, and Quantum Direct Product). -/
public structure ExactScalarRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  conj : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  conj_zero : conj zero = zero
  conj_one : conj one = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_invol : ∀ a, conj (conj a) = a

namespace ExactScalarRing

public theorem add_zero {R : Type} (S : ExactScalarRing R) (a : R) :
    S.add a S.zero = a := by
  rw [S.add_comm, S.zero_add]

public theorem mul_one {R : Type} (S : ExactScalarRing R) (a : R) :
    S.mul a S.one = a := by
  rw [S.mul_comm, S.one_mul]

public theorem right_distrib {R : Type} (S : ExactScalarRing R) (a b c : R) :
    S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm, S.left_distrib, S.mul_comm c a, S.mul_comm c b]

public theorem add_left_cancel {R : Type} (S : ExactScalarRing R) {a b c : R}
    (h : S.add a b = S.add a c) : b = c := by
  have h1 : S.add (S.neg a) (S.add a b) = S.add (S.neg a) (S.add a c) := congrArg (S.add (S.neg a)) h
  rw [← S.add_assoc, ← S.add_assoc, S.add_comm (S.neg a) a, S.add_neg, S.zero_add, S.zero_add] at h1
  exact h1

public theorem mul_zero {R : Type} (S : ExactScalarRing R) (a : R) :
    S.mul a S.zero = S.zero := by
  have h : S.add (S.mul a S.zero) (S.mul a S.zero) = S.add (S.mul a S.zero) S.zero := by
    rw [← S.left_distrib, S.zero_add, S.add_zero]
  exact S.add_left_cancel h

public theorem zero_mul {R : Type} (S : ExactScalarRing R) (a : R) :
    S.mul S.zero a = S.zero := by
  rw [S.mul_comm, S.mul_zero]

public theorem neg_eq_of_add_eq_zero {R : Type} (S : ExactScalarRing R) {a b : R}
    (h : S.add a b = S.zero) : b = S.neg a := by
  apply S.add_left_cancel (a := a)
  rw [h, S.add_neg]

public theorem neg_mul {R : Type} (S : ExactScalarRing R) (a b : R) :
    S.mul (S.neg a) b = S.neg (S.mul a b) := by
  apply S.neg_eq_of_add_eq_zero
  rw [← S.right_distrib, S.add_neg, S.zero_mul]

public theorem mul_neg {R : Type} (S : ExactScalarRing R) (a b : R) :
    S.mul a (S.neg b) = S.neg (S.mul a b) := by
  rw [S.mul_comm, S.neg_mul, S.mul_comm]

public theorem neg_neg {R : Type} (S : ExactScalarRing R) (a : R) :
    S.neg (S.neg a) = a := by
  symm
  apply S.neg_eq_of_add_eq_zero
  rw [S.add_comm, S.add_neg]

public theorem conj_neg {R : Type} (S : ExactScalarRing R) (a : R) :
    S.conj (S.neg a) = S.neg (S.conj a) := by
  apply S.neg_eq_of_add_eq_zero
  rw [← S.conj_add, S.add_neg, S.conj_zero]

end ExactScalarRing

/-- Positive-definite exact field extension (e.g., $\mathbb{R}$, $\mathbb{C}$, or any
    subfield of $\mathbb{C}$), capturing literal Hilbert-space inner-product positivity
    needed for `ISQLS(4)` non-existence. -/
public structure PositiveDefiniteField (R : Type) extends ExactScalarRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  sum_sq_eq_zero : ∀ {n : Nat} (f : Fin n → R),
    (Fin.foldl n (fun acc i => add acc (mul (conj (f i)) (f i))) zero) = zero →
    ∀ i, f i = zero

end
end QlsFrontier
