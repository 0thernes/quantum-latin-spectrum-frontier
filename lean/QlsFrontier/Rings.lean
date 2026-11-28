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

/-- Exact biquadratic ring $\mathbb{Z}[\sqrt{2}, \sqrt{113}]$ with basis
    `c0 + c1*√2 + c2*√113 + c3*√226`, used for exact `MCISQLS(16)` scaled by $30\sqrt{113}$. -/
public structure ZBiQuad2_113 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace ZBiQuad2_113

public def zero : ZBiQuad2_113 := ⟨0, 0, 0, 0⟩
public def one : ZBiQuad2_113 := ⟨1, 0, 0, 0⟩
public def ofInt (n : Int) : ZBiQuad2_113 := ⟨n, 0, 0, 0⟩
public def neg (x : ZBiQuad2_113) : ZBiQuad2_113 := ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
public def add (x y : ZBiQuad2_113) : ZBiQuad2_113 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
public def sub (x y : ZBiQuad2_113) : ZBiQuad2_113 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩
public def mul (x y : ZBiQuad2_113) : ZBiQuad2_113 :=
  ⟨ x.c0 * y.c0 + 2 * x.c1 * y.c1 + 113 * x.c2 * y.c2 + 226 * x.c3 * y.c3,
    x.c0 * y.c1 + x.c1 * y.c0 + 113 * (x.c2 * y.c3 + x.c3 * y.c2),
    x.c0 * y.c2 + x.c2 * y.c0 + 2 * (x.c1 * y.c3 + x.c3 * y.c1),
    x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 ⟩

public instance : Zero ZBiQuad2_113 := ⟨zero⟩
public instance : One ZBiQuad2_113 := ⟨one⟩
public instance : Neg ZBiQuad2_113 := ⟨neg⟩
public instance : Add ZBiQuad2_113 := ⟨add⟩
public instance : Sub ZBiQuad2_113 := ⟨sub⟩
public instance : Mul ZBiQuad2_113 := ⟨mul⟩

public def dot (u v : List ZBiQuad2_113) : ZBiQuad2_113 :=
  (u.zip v).foldl (fun acc (x, y) => acc + x * y) zero

end ZBiQuad2_113

/-- Exact totally-real cyclic abelian cubic ring $\mathbb{Z}[\theta] / (\theta^3 - 11\theta^2 + 31\theta - 13)$
    (discriminant $3136 = 56^2 = 2^6 \cdot 7^2$, irreducible over $\mathbb{Q}$ since no divisor of $13$
    is a root), represented in power basis `c0 + c1*θ + c2*θ^2`.
    Used for exact `MCISQLS(13)` (`91/91` rays) scaled by $52$.
    Reduction identities:
    - $\theta^3 = 13 - 31\theta + 11\theta^2$
    - $\theta^4 = 143 - 328\theta + 90\theta^2$ -/
public structure ZCubic13 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

namespace ZCubic13

public def zero : ZCubic13 := ⟨0, 0, 0⟩
public def one : ZCubic13 := ⟨1, 0, 0⟩
public def ofInt (n : Int) : ZCubic13 := ⟨n, 0, 0⟩
public def neg (x : ZCubic13) : ZCubic13 := ⟨-x.c0, -x.c1, -x.c2⟩
public def add (x y : ZCubic13) : ZCubic13 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
public def sub (x y : ZCubic13) : ZCubic13 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
public def mul (x y : ZCubic13) : ZCubic13 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c1 * y.c2 + x.c2 * y.c1
  let p4 := x.c2 * y.c2
  ⟨p0 + 13 * p3 + 143 * p4,
   p1 - 31 * p3 - 328 * p4,
   p2 + 11 * p3 + 90 * p4⟩

public instance : Zero ZCubic13 := ⟨zero⟩
public instance : One ZCubic13 := ⟨one⟩
public instance : Neg ZCubic13 := ⟨neg⟩
public instance : Add ZCubic13 := ⟨add⟩
public instance : Sub ZCubic13 := ⟨sub⟩
public instance : Mul ZCubic13 := ⟨mul⟩

public def dot (u v : List ZCubic13) : ZCubic13 :=
  (u.zip v).foldl (fun acc (x, y) => acc + x * y) zero

end ZCubic13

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

public theorem neg_add_rev {R : Type} (S : ExactScalarRing R) (a b : R) :
    S.neg (S.add a b) = S.add (S.neg a) (S.neg b) := by
  apply Eq.symm
  apply S.neg_eq_of_add_eq_zero
  rw [S.add_assoc, ← S.add_assoc b (S.neg a) (S.neg b), S.add_comm b (S.neg a),
      S.add_assoc (S.neg a) b (S.neg b), S.add_neg, S.add_zero, S.add_neg]

public theorem neg_zero {R : Type} (S : ExactScalarRing R) : S.neg S.zero = S.zero := by
  symm
  apply S.neg_eq_of_add_eq_zero
  exact S.zero_add S.zero

/-- Canonical natural-number embedding into an `ExactScalarRing`. -/
public def natCast {R : Type} (S : ExactScalarRing R) : Nat → R
  | 0 => S.zero
  | n + 1 => S.add (natCast S n) S.one

public theorem natCast_zero {R : Type} (S : ExactScalarRing R) : S.natCast 0 = S.zero := rfl

public theorem natCast_one {R : Type} (S : ExactScalarRing R) : S.natCast 1 = S.one := by
  change S.add S.zero S.one = S.one
  exact S.zero_add S.one

public theorem natCast_add {R : Type} (S : ExactScalarRing R) (a b : Nat) :
    S.natCast (a + b) = S.add (S.natCast a) (S.natCast b) := by
  induction b with
  | zero => simp [natCast, S.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast, ih, natCast, S.add_assoc]

public theorem natCast_mul {R : Type} (S : ExactScalarRing R) (a b : Nat) :
    S.natCast (a * b) = S.mul (S.natCast a) (S.natCast b) := by
  induction b with
  | zero => simp [natCast, S.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, S.left_distrib, S.mul_one]

/-- Canonical integer embedding $\mathbb{Z} \to R$ into any `ExactScalarRing`. -/
public def intCast {R : Type} (S : ExactScalarRing R) : Int → R
  | Int.ofNat n => S.natCast n
  | Int.negSucc n => S.neg (S.natCast (n + 1))

public theorem intCast_zero {R : Type} (S : ExactScalarRing R) : S.intCast 0 = S.zero := rfl

public theorem intCast_one {R : Type} (S : ExactScalarRing R) : S.intCast 1 = S.one :=
  S.natCast_one

public theorem intCast_ofNat {R : Type} (S : ExactScalarRing R) (n : Nat) :
    S.intCast (n : Int) = S.natCast n := rfl

public theorem intCast_neg {R : Type} (S : ExactScalarRing R) (z : Int) :
    S.intCast (-z) = S.neg (S.intCast z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact S.neg_zero.symm
    | succ k => rfl
  | negSucc n =>
    change S.natCast (n + 1) = S.neg (S.neg (S.natCast (n + 1)))
    exact (S.neg_neg _).symm

public theorem intCast_sub_nat {R : Type} (S : ExactScalarRing R) (a b : Nat) :
    S.intCast ((a : Int) - (b : Int)) = S.add (S.natCast a) (S.neg (S.natCast b)) := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : (((b + k : Nat) : Int) - (b : Int)) = (k : Int) := by omega
    rw [heq, intCast_ofNat, natCast_add, S.add_comm (S.natCast b), S.add_assoc, S.add_neg, S.add_zero]
  · have hlt : a < b := Nat.lt_of_not_ge h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have heq : ((a : Int) - (b : Int)) = Int.negSucc k := by omega
    rw [heq]
    change S.neg (S.natCast (k + 1)) = S.add (S.natCast a) (S.neg (S.natCast b))
    have hbk : b = a + (k + 1) := by omega
    rw [hbk, S.natCast_add a (k + 1), S.neg_add_rev (S.natCast a) (S.natCast (k + 1)),
        ← S.add_assoc, S.add_neg, S.zero_add]

public theorem intCast_add {R : Type} (S : ExactScalarRing R) (x y : Int) :
    S.intCast (x + y) = S.add (S.intCast x) (S.intCast y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact S.natCast_add a b
    | negSucc b =>
      have h : (Int.ofNat a + Int.negSucc b) = ((a : Int) - ((b + 1 : Nat) : Int)) := by
        change (a : Int) + (-((b + 1 : Nat) : Int)) = _; omega
      rw [h, S.intCast_sub_nat]
      rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : (Int.negSucc a + Int.ofNat b) = ((b : Int) - ((a + 1 : Nat) : Int)) := by
        change (-((a + 1 : Nat) : Int)) + (b : Int) = _; omega
      rw [h, S.intCast_sub_nat, S.add_comm]
      rfl
    | negSucc b =>
      have h : (Int.negSucc a + Int.negSucc b) = -(((a + 1 + (b + 1) : Nat) : Int)) := by
        change (-((a + 1 : Nat) : Int)) + (-((b + 1 : Nat) : Int)) = _; omega
      rw [h, S.intCast_neg, S.intCast_ofNat, S.natCast_add, S.neg_add_rev]
      rfl

public theorem intCast_mul {R : Type} (S : ExactScalarRing R) (x y : Int) :
    S.intCast (x * y) = S.mul (S.intCast x) (S.intCast y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact S.natCast_mul a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -(((a * (b + 1) : Nat) : Int)) := by
        change (a : Int) * (-((b + 1 : Nat) : Int)) = _; grind
      rw [h, S.intCast_neg, S.intCast_ofNat, S.natCast_mul]
      change S.neg (S.mul (S.natCast a) (S.natCast (b + 1))) = S.mul (S.natCast a) (S.neg (S.natCast (b + 1)))
      exact (S.mul_neg _ _).symm
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -((((a + 1) * b : Nat) : Int)) := by
        change (-((a + 1 : Nat) : Int)) * (b : Int) = _; grind
      rw [h, S.intCast_neg, S.intCast_ofNat, S.natCast_mul]
      change S.neg (S.mul (S.natCast (a + 1)) (S.natCast b)) = S.mul (S.neg (S.natCast (a + 1))) (S.natCast b)
      exact (S.neg_mul _ _).symm
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = (((a + 1) * (b + 1) : Nat) : Int) := by
        change (-((a + 1 : Nat) : Int)) * (-((b + 1 : Nat) : Int)) = _; grind
      rw [h, S.intCast_ofNat, S.natCast_mul]
      change S.mul (S.natCast (a + 1)) (S.natCast (b + 1)) =
             S.mul (S.neg (S.natCast (a + 1))) (S.neg (S.natCast (b + 1)))
      rw [S.neg_mul, S.mul_neg, S.neg_neg]

/-- Natural-number exponentiation in an `ExactScalarRing`. -/
public def ringPow {R : Type} (S : ExactScalarRing R) (a : R) : Nat → R
  | 0 => S.one
  | k + 1 => S.mul a (ringPow S a k)

end ExactScalarRing

/-- Positive-definite exact integral domain with Hermitian conjugation (e.g., $\mathbb{Z}$,
    $\mathbb{R}$, $\mathbb{C}$, or any subring of $\mathbb{C}$), capturing literal Hilbert-space
    inner-product positivity needed for `ISQLS(4)` non-existence. -/
public structure PositiveDefiniteField (R : Type) extends ExactScalarRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  sum_sq_eq_zero : ∀ {n : Nat} (f : Fin n → R),
    (Fin.foldl n (fun acc i => add acc (mul (conj (f i)) (f i))) zero) = zero →
    ∀ i, f i = zero

/-- True positive-definite division field (with multiplicative inverses, e.g., $\mathbb{Q}$,
    $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}(\sqrt{d})$), supporting projective ray scaling and
    maximal-cardinality preservation under Quantum Direct Product. -/
public structure ExactField (R : Type) extends PositiveDefiniteField R where
  inv : R → R
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace ExactField

public theorem inv_mul_cancel {R : Type} (F : ExactField R) {a : R} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

public theorem mul_ne_zero {R : Type} (F : ExactField R) {a b : R}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  cases F.mul_eq_zero a b h with
  | inl h0 => exact ha h0
  | inr h0 => exact hb h0

public theorem inv_ne_zero {R : Type} (F : ExactField R) {a : R} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro h0
  have h1 := F.mul_inv_cancel a ha
  rw [h0, F.toExactScalarRing.mul_zero] at h1
  exact F.one_ne_zero h1.symm

end ExactField

end
end QlsFrontier
