module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Standalone Palomar Comparator Challenge (`PalomarChallenge.lean`)

Self-contained statement-only challenge module (zero local project imports, zero Mathlib)
for `lake comparator --config comparator.json --paranoid` and Palomar Registry isolated
canonical-challenge verification. Contains verbatim copies of all pure definitions
transitively referenced by the 31 Palomar Comparator theorem targets.
-/

namespace QlsFrontier
@[expose] public section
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
public def proportional {d : Int} (u v : List (ZSqrt d)) : Bool :=
  let pairs := u.zip v
  pairs.all fun (ui, vi) =>
    pairs.all fun (uj, vj) =>
      ui * vj == uj * vi
end ZSqrt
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
public def intDot (u v : List Int) : Int :=
  (u.zip v).foldl (fun acc (x, y) => acc + x * y) 0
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
public def natCast {R : Type} (S : ExactScalarRing R) : Nat → R
  | 0 => S.zero
  | n + 1 => S.add (natCast S n) S.one
public def intCast {R : Type} (S : ExactScalarRing R) : Int → R
  | Int.ofNat n => S.natCast n
  | Int.negSucc n => S.neg (S.natCast (n + 1))
public def ringPow {R : Type} (S : ExactScalarRing R) (a : R) : Nat → R
  | 0 => S.one
  | k + 1 => S.mul a (ringPow S a k)
end ExactScalarRing
public structure PositiveDefiniteField (R : Type) extends ExactScalarRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  sum_sq_eq_zero : ∀ {n : Nat} (f : Fin n → R),
    (Fin.foldl n (fun acc i => add acc (mul (conj (f i)) (f i))) zero) = zero →
    ∀ i, f i = zero
public structure ExactField (R : Type) extends PositiveDefiniteField R where
  inv : R → R
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
public def finSum {R : Type} (S : ExactScalarRing R) {n : Nat} (f : Fin n → R) : R :=
  Fin.foldl n (fun acc i => S.add acc (f i)) S.zero
public def innerProd {R : Type} (S : ExactScalarRing R) {n : Nat} (u v : Fin n → R) : R :=
  finSum S (fun k => S.mul (S.conj (u k)) (v k))
public def stdBasis {R : Type} (S : ExactScalarRing R) {n : Nat} (i : Fin n) : Fin n → R :=
  fun k => if k = i then S.one else S.zero
public def kronecker {R : Type} (S : ExactScalarRing R) {α : Type} [DecidableEq α] (a b : α) : R :=
  if a = b then S.one else S.zero
public def SameRay {R : Type} (S : ExactScalarRing R) {n : Nat} (u v : Fin n → R) : Prop :=
  ∃ c : R, c ≠ S.zero ∧ ∀ k : Fin n, u k = S.mul c (v k)
public def IsOrthonormalBasis {R : Type} (S : ExactScalarRing R) {n : Nat}
    (B : Fin n → Fin n → R) : Prop :=
  ∀ i j : Fin n, innerProd S (B i) (B j) = kronecker S i j
public def IsQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  (∀ i : Fin n, IsOrthonormalBasis S (fun j => Q i j)) ∧
  (∀ j : Fin n, IsOrthonormalBasis S (fun i => Q i j))
public def IsSymmetricQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  ∀ i j : Fin n, SameRay S (Q i j) (Q j i)
public def IsIdempotentQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  ∀ i : Fin n, SameRay S (Q i i) (stdBasis S i)
public def IsISQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  IsQLS S Q ∧ IsSymmetricQLS S Q ∧ IsIdempotentQLS S Q
public def IsMCQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  IsQLS S Q ∧
  ∀ i₁ j₁ i₂ j₂ : Fin n, SameRay S (Q i₁ j₁) (Q i₂ j₂) → (i₁ = i₂ ∧ j₁ = j₂)
public def IsComplexHadamard {R : Type} (S : ExactScalarRing R) {n : Nat}
    (invSqrtN : R) (H : Fin n → Fin n → R) : Prop :=
  (∀ r c : Fin n, S.mul (S.conj (H r c)) (H r c) = S.one) ∧
  (∀ c₁ c₂ : Fin n,
    S.mul (S.mul (S.conj invSqrtN) invSqrtN)
      (innerProd S (fun r => H r c₁) (fun r => H r c₂)) = kronecker S c₁ c₂)
public def schurQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (invSqrtN : R) (H1 H2 : Fin n → Fin n → R) (perm : Fin n → Fin n) :
    Fin n → Fin n → Fin n → R :=
  fun i j r => S.mul invSqrtN (S.mul (H1 r i) (S.conj (H2 (perm r) j)))
public def IsMCISQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  IsISQLS S Q ∧
  ∀ i₁ j₁ i₂ j₂ : Fin n, i₁.val ≤ j₁.val → i₂.val ≤ j₂.val →
    SameRay S (Q i₁ j₁) (Q i₂ j₂) → (i₁ = i₂ ∧ j₁ = j₂)
public def IsPOA {R : Type} (S : ExactScalarRing R) (m : Nat)
    (P : (i j : Fin m) → i ≠ j → Fin (m - 1) → R) : Prop :=
  (∀ i j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂),
    innerProd S (P i j₁ h₁) (P i j₂ h₂) = kronecker S j₁ j₂) ∧
  (∀ j i₁ i₂ (h₁ : i₁ ≠ j) (h₂ : i₂ ≠ j),
    innerProd S (P i₁ j h₁) (P i₂ j h₂) = kronecker S i₁ i₂)
public structure FinAbelianGroup (n : Nat) where
  zero : Fin n
  add : Fin n → Fin n → Fin n
  neg : Fin n → Fin n
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
namespace FinAbelianGroup
public def sub {n : Nat} (G : FinAbelianGroup n) (a b : Fin n) : Fin n :=
  G.add a (G.neg b)
end FinAbelianGroup
def firstNonZeroSignInt : List Int → Int
  | [] => 1
  | x :: xs =>
    if x > 0 then 1
    else if x < 0 then -1
    else firstNonZeroSignInt xs
def canonSignInt (v : List Int) : List Int :=
  let s := firstNonZeroSignInt v
  v.map (fun x => s * x)
def zsqrtCanonFlat {d : Int} (v : List (ZSqrt d)) : List Int :=
  canonSignInt (v.flatMap (fun z => [z.a, z.b]))
def zbiquad2_113CanonFlat (v : List ZBiQuad2_113) : List Int :=
  canonSignInt (v.flatMap (fun z => [z.c0, z.c1, z.c2, z.c3]))
def zcubic13CanonFlat (v : List ZCubic13) : List Int :=
  canonSignInt (v.flatMap (fun z => [z.c0, z.c1, z.c2]))
public def bjorckCD (m : Nat) : Nat → Int × Int
  | 0 => (0, 1)
  | 1 => (1, 0)
  | k + 1 =>
    let p := bjorckCD m k
    (-(2 * (m : Int) + 1) * p.1 + ((m : Int) + 1) * p.2, -((m : Int) + 1) * p.1)
public def dualPuncturedBlock {R : Type} (S : ExactScalarRing R) (m : Nat) (hm : m ≥ 2)
    (A : Fin (m - 1) → Fin (m - 1) → Fin (m - 1) → R)
    (P : (i j : Fin m) → i ≠ j → Fin (m - 1) → R)
    (Q1 Q2 : Fin m → Fin m → Fin m → R) :
    Fin ((m - 1) + m) → Fin ((m - 1) + m) → Fin ((m - 1) + m) → R :=
  fun i j k =>
    if hi : i.val < m - 1 then
      if hj : j.val < m - 1 then
        if hk : k.val < m - 1 then
          A ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩
        else S.zero
      else
        if hk : k.val < m - 1 then S.zero
        else
          Q1 ⟨i.val + 1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_right hi 1) (Nat.sub_add_cancel (Nat.le_of_succ_le hm))⟩
             ⟨j.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩
             ⟨k.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩
    else
      if hj : j.val < m - 1 then
        if hk : k.val < m - 1 then S.zero
        else
          Q2 ⟨j.val + 1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_right hj 1) (Nat.sub_add_cancel (Nat.le_of_succ_le hm))⟩
             ⟨i.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
             ⟨k.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩
      else
        let im : Fin m := ⟨i.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
        let jm : Fin m := ⟨j.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩
        if hij : im = jm then
          if hk : k.val < m - 1 then S.zero
          else stdBasis S jm ⟨k.val - (m - 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩
        else
          if hk : k.val < m - 1 then
            P im jm hij ⟨k.val, hk⟩
          else S.zero
public def groupCovariantQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (G : FinAbelianGroup n) (M : Fin n → Fin n → R) :
    Fin n → Fin n → Fin n → R :=
  fun i j k =>
    if i = j then stdBasis S i k
    else M (G.sub j i) (G.sub k i)
public theorem div_lt_of_lt_mul_right {k n m : Nat} (h : k < n * m) : k / m < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ h)
public def directProductISQLS {R : Type} (S : ExactScalarRing R) {n m : Nat}
    (hm : m > 0)
    (A : Fin n → Fin n → Fin n → R)
    (B : Fin m → Fin m → Fin m → R)
    (C : Fin m → Fin m → Fin m → R) :
    Fin (n * m) → Fin (n * m) → Fin (n * m) → R :=
  fun i j k =>
    let i1 : Fin n := ⟨i.val / m, div_lt_of_lt_mul_right i.isLt⟩
    let i2 : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
    let j1 : Fin n := ⟨j.val / m, div_lt_of_lt_mul_right j.isLt⟩
    let j2 : Fin m := ⟨j.val % m, Nat.mod_lt j.val hm⟩
    let k1 : Fin n := ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩
    let k2 : Fin m := ⟨k.val % m, Nat.mod_lt k.val hm⟩
    let second : R :=
      if i1 = j1 then B i2 j2 k2
      else if i1.val < j1.val then C i2 j2 k2
      else C j2 i2 k2
    S.mul (A i1 j1 k1) second
public def z5Group : FinAbelianGroup 5 where
  zero := ⟨0, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
def poa5Grid : List (List (Option (List (ZSqrt 5)))) := [[none, some [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], some [⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], some [⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], some [⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]], [some [⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], none, some [⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩], some [⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], some [⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩]], [some [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩], some [⟨1, 1⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩], none, some [⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩], some [⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩]], [some [⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩], some [⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩], some [⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩], none, some [⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩]], [some [⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩], some [⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩], some [⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩], some [⟨-2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩], none]]
def poa5Cell (i j : Nat) : List (ZSqrt 5) :=
  match (poa5Grid.getD i []).getD j none with
  | some v => v
  | none => []
def checkPoa5Ortho : Bool :=
  let rowsOk := (List.range 5).all fun i =>
    (List.range 5).all fun j1 =>
      (List.range 5).all fun j2 =>
        if j1 == i || j2 == i then true
        else
          let ip := ZSqrt.dot (poa5Cell i j1) (poa5Cell i j2)
          if j1 == j2 then ip == ⟨16, 0⟩ else ip == ZSqrt.zero
  let colsOk := (List.range 5).all fun j =>
    (List.range 5).all fun i1 =>
      (List.range 5).all fun i2 =>
        if i1 == j || i2 == j then true
        else
          let ip := ZSqrt.dot (poa5Cell i1 j) (poa5Cell i2 j)
          if i1 == i2 then ip == ⟨16, 0⟩ else ip == ZSqrt.zero
  rowsOk && colsOk
def poa5ActiveCells : List (Nat × Nat) :=
  (List.range 5).flatMap fun i =>
    ((List.range 5).filter (fun j => j != i)).map (fun j => (i, j))
def checkPoa5Distinct20 : Bool :=
  poa5ActiveCells.length == 20 &&
  poa5ActiveCells.all fun c1 =>
    poa5ActiveCells.all fun c2 =>
      if c1 == c2 then true
      else !(ZSqrt.proportional (poa5Cell c1.1 c1.2) (poa5Cell c2.1 c2.2))
def qls5_25Grid : List (List (List ZBiQuad)) := [[[⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 2, 0, 0⟩]], [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩], [⟨-2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 0⟩,⟨1, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-3, 0, 0, 0⟩,⟨2, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨2, 0, 0, 0⟩], [⟨0, 0, -1, 0⟩,⟨-1, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨3, 0, 0, 0⟩,⟨0, 0, 0, 0⟩]], [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩], [⟨0, 0, 1, 0⟩,⟨3, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩,⟨2, 0, 0, 0⟩], [⟨2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, 1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 0⟩,⟨3, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩,⟨0, 0, 0, 0⟩]], [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, -1, 0, 0⟩], [⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩,⟨1, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨3, 0, 0, 0⟩], [⟨2, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩], [⟨0, 0, -1, 0⟩,⟨-2, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-3, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩]], [[⟨0, 0, 0, 0⟩,⟨0, 1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, -1, 0, 0⟩,⟨0, 1, 0, 0⟩], [⟨0, 0, 1, 0⟩,⟨0, 0, 0, 0⟩,⟨3, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨1, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩,⟨2, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-2, 0, 0, 0⟩,⟨-4, 0, 0, 0⟩], [⟨0, 0, 1, 0⟩,⟨-2, 0, 0, 0⟩,⟨-3, 0, 0, 0⟩,⟨0, 0, 0, 0⟩,⟨-1, 0, 0, 0⟩], [⟨-2, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩,⟨0, 0, -1, 0⟩,⟨0, 0, 0, 0⟩]]]
def qls5_25Cell (i j : Nat) : List ZBiQuad :=
  (qls5_25Grid.getD i []).getD j []
def checkQls5_25Ortho : Bool :=
  let rowsOk := (List.range 5).all fun i =>
    (List.range 5).all fun j1 =>
      (List.range 5).all fun j2 =>
        let ip := ZBiQuad.dot (qls5_25Cell i j1) (qls5_25Cell i j2)
        if j1 == j2 then ip == ZBiQuad.ofInt 24 else ip == ZBiQuad.zero
  let colsOk := (List.range 5).all fun j =>
    (List.range 5).all fun i1 =>
      (List.range 5).all fun i2 =>
        let ip := ZBiQuad.dot (qls5_25Cell i1 j) (qls5_25Cell i2 j)
        if i1 == i2 then ip == ZBiQuad.ofInt 24 else ip == ZBiQuad.zero
  rowsOk && colsOk
def qls5AllCells : List (Nat × Nat) :=
  (List.range 5).flatMap fun i => (List.range 5).map (fun j => (i, j))
def checkQls5_25Distinct25 : Bool :=
  qls5AllCells.length == 25 &&
  qls5AllCells.all fun c1 =>
    qls5AllCells.all fun c2 =>
      if c1 == c2 then true
      else !(ZBiQuad.proportional (qls5_25Cell c1.1 c1.2) (qls5_25Cell c2.1 c2.2))
def paleyMask (p : Nat) : Nat :=
  (List.range p).foldl (fun acc x => acc ||| (1 <<< ((x * x) % p))) 1
def isPaleyQR (p r : Nat) : Int :=
  if ((paleyMask p) >>> (r % p)) &&& 1 == 1 then 1 else 0
def checkPaleyAutocorr (p : Nat) : Bool :=
  let m := (p - 3) / 4
  (List.range (p - 1)).all fun d0 =>
    let d := d0 + 1
    let counts := (List.range p).foldl (fun (c11, c10, c01, c00) r =>
      let a := isPaleyQR p r == 1
      let b := isPaleyQR p ((r + d) % p) == 1
      match a, b with
      | true, true => (c11 + 1, c10, c01, c00)
      | true, false => (c11, c10 + 1, c01, c00)
      | false, true => (c11, c10, c01 + 1, c00)
      | false, false => (c11, c10, c01, c00 + 1)
    ) (0, 0, 0, 0)
    counts == (m + 1, m + 1, m + 1, m)
def isPerm (p : Nat) (perm : List Nat) : Bool :=
  perm.length == p && (List.range p).all (fun k => perm.contains k)
def bjorckSig (p : Nat) (perm : List Nat) (i j : Nat) : List Int :=
  let mask := paleyMask p
  let inS := fun idx => if (mask >>> idx) &&& 1 == 1 then (1 : Int) else 0
  let raw := (List.range p).map fun r =>
    let pr := perm.getD r 0
    inS ((pr + p - j % p) % p) - inS ((r + p - i % p) % p)
  let e0 := raw.getD 0 0
  raw.map (fun e => e - e0)
def perm_p23_528 : List Nat := [6, 2, 3, 4, 9, 7, 8, 10, 12, 13, 14, 15, 16, 1, 17, 20, 18, 19, 0, 5, 21, 22, 11]
def reps_p23_528 : List (Nat × Nat) := [(1,5), (1,6), (1,11), (1,4), (16,5), (16,6), (12,5), (12,6), (16,11), (12,11), (16,4), (12,4), (1,20), (18,5), (18,6), (8,5), (8,6), (18,11), (18,4), (1,3), (8,11), (8,4), (16,20), (12,20), (6,5), (6,6), (6,11), (6,4), (16,3), (12,3), (18,20), (8,20), (18,3), (6,20), (8,3), (6,3), (1,16), (2,5), (2,6), (13,5), (13,6), (2,11), (1,21), (2,4), (13,11), (13,4), (9,5), (9,6), (16,16), (12,16), (9,11), (9,4), (16,21), (12,21), (1,13), (1,17), (2,20), (18,16), (3,5), (3,6), (13,20), (8,16), (3,11), (1,2), (3,4), (18,21), (16,13), (12,13), (1,0), (2,3), (16,17), (4,5), (4,6), (12,17), (9,20), (8,21), (6,16), (13,3), (0,5), (0,6), (22,5), (22,6), (4,11), (4,4), (16,2), (12,2), (1,15), (6,21), (9,3), (0,11), (0,4), (16,0), (12,0), (22,11), (22,4), (21,5), (21,6), (21,11), (21,4), (16,15), (12,15), (18,13), (18,17), (3,20), (8,13), (8,17), (18,2), (4,20), (3,3), (6,13), (18,0), (8,2), (1,10), (6,17), (8,0), (1,8), (0,20), (22,20), (20,5), (20,6), (4,3), (6,2), (1,18), (18,15), (6,0), (20,11), (16,10), (12,10), (21,20), (1,14), (20,4), (15,5), (8,15), (15,6), (0,3), (11,5), (11,6), (16,8), (12,8), (22,3), (15,11), (11,11), (15,4), (11,4), (6,15), (16,18), (12,18), (21,3), (16,14), (12,14), (18,10), (8,10), (18,8), (20,20), (8,8), (18,18), (15,20), (6,10), (11,20), (18,14), (8,18), (20,3), (6,8), (8,14), (15,3), (11,3), (6,18), (6,14), (2,16), (13,16), (2,21), (9,16), (13,21), (9,21), (2,13), (2,17), (3,16), (13,13), (13,17), (2,2), (3,21), (9,13), (9,17), (4,16), (2,0), (13,2), (1,12), (13,0), (0,16), (1,7), (22,16), (17,5), (17,6), (4,21), (9,2), (9,0), (2,15), (0,21), (1,9), (1,19), (21,16), (17,11), (16,12), (12,12), (22,21), (13,15), (19,5), (19,6), (17,4), (16,7), (12,7), (7,5), (7,6), (19,11), (9,15), (19,4), (21,21), (7,11), (7,4), (16,9), (16,19), (12,9), (12,19), (3,13), (3,17), (4,13), (3,2), (4,17), (3,0), (2,10), (0,13), (1,22), (0,17), (18,12), (2,8), (22,13), (13,10), (22,17), (8,12), (14,5), (18,7), (14,6), (20,16), (17,20), (13,8), (10,5), (10,6), (8,7), (4,2), (4,0), (3,15), (21,13), (14,11), (2,18), (0,2), (9,10), (21,17), (14,4), (15,16), (10,11), (19,20), (22,2), (2,14), (11,16), (20,21), (0,0), (18,9), (16,22), (18,19), (12,22), (9,8), (10,4), (6,12), (13,18), (22,0), (5,5), (7,20), (5,6), (8,9), (8,19), (17,3), (13,14), (6,7), (4,15), (21,2), (15,21), (11,21), (9,18), (5,11), (21,0), (19,3), (5,4), (9,14), (0,15), (6,9), (16,1), (6,19), (12,1), (22,15), (7,3), (21,15), (3,10), (18,22), (20,13), (3,8), (20,17), (14,20), (8,22), (10,20), (4,10), (15,13), (3,18), (11,13), (15,17), (11,17), (4,8), (20,2), (3,14), (6,22), (14,3), (18,1), (0,10), (5,20), (20,0), (10,3), (22,10), (8,1), (0,8), (22,8), (15,2), (4,18), (11,2), (15,0), (4,14), (11,0), (21,10), (0,18), (5,3), (20,15), (6,1), (21,8), (22,18), (0,14), (22,14), (15,15), (11,15), (21,18), (21,14), (20,10), (20,8), (15,10), (11,10), (15,8), (20,18), (11,8), (20,14), (15,18), (11,18), (15,14), (11,14), (2,12), (2,7), (13,12), (17,16), (13,7), (9,12), (2,9), (19,16), (2,19), (17,21), (9,7), (13,9), (7,16), (13,19), (19,21), (9,9), (9,19), (7,21), (3,12), (2,22), (14,16), (17,13), (3,7), (17,17), (13,22), (10,16), (19,13), (4,12), (19,17), (14,21), (9,22), (3,9), (3,19), (2,1), (4,7), (17,2), (10,21), (7,13), (7,17), (0,12), (5,16), (17,0), (13,1), (22,12), (0,7), (22,7), (19,2), (4,9), (4,19), (19,0), (5,21), (7,2), (9,1), (21,12), (7,0), (0,9), (0,19), (17,15), (21,7), (22,9), (22,19), (19,15), (21,9), (21,19), (7,15), (3,22), (14,13), (14,17), (10,13), (10,17), (4,22), (14,2), (5,13), (10,2), (5,17), (3,1), (14,0), (0,22), (10,0), (20,12), (17,10), (22,22), (17,8), (20,7), (5,2), (4,1), (19,10), (15,12), (14,15), (11,12), (21,22), (5,0), (19,8), (10,15), (7,10), (15,7), (0,1), (17,18), (11,7), (20,9), (20,19), (22,1), (7,8), (17,14), (19,18), (5,15), (15,9), (15,19), (11,9), (19,14), (11,19), (21,1), (7,18), (7,14), (14,10), (10,10), (20,22), (14,8), (10,8), (15,22), (11,22), (14,18), (5,10), (10,18), (14,14), (5,8), (20,1), (10,14), (5,18), (15,1), (11,1), (5,14), (17,12), (17,7), (19,12), (19,7), (7,12), (17,9), (17,19), (7,7), (19,9), (19,19), (7,9), (7,19), (14,12), (10,12), (17,22), (14,7), (10,7), (19,22), (5,12), (14,9), (14,19), (7,22), (10,9), (10,19), (5,7), (17,1), (19,1), (5,9), (5,19), (7,1), (14,22), (10,22), (5,22), (14,1), (10,1), (5,1)]
def perm_p11_120 : List Nat := [3, 4, 6, 9, 5, 1, 10, 8, 7, 0, 2]
def reps_p11_120 : List (Nat × Nat) := [(9,9), (1,9), (9,2), (3,9), (1,2), (9,5), (1,5), (3,2), (3,5), (9,10), (1,10), (9,0), (4,9), (1,0), (3,10), (9,3), (1,3), (4,2), (5,9), (3,0), (9,7), (4,5), (1,7), (8,9), (3,3), (5,2), (5,5), (3,7), (0,9), (9,8), (8,2), (1,8), (7,9), (8,5), (0,2), (3,8), (0,5), (7,2), (7,5), (4,10), (4,0), (5,10), (4,3), (5,0), (10,9), (2,9), (8,10), (4,7), (9,4), (1,4), (8,0), (5,3), (0,10), (10,2), (2,2), (5,7), (9,1), (7,10), (3,4), (0,0), (9,6), (10,5), (8,3), (2,5), (1,6), (4,8), (6,9), (7,0), (8,7), (0,3), (3,1), (3,6), (6,2), (5,8), (7,3), (0,7), (6,5), (7,7), (8,8), (0,8), (7,8), (10,10), (2,10), (10,0), (2,0), (4,4), (10,3), (2,3), (6,10), (4,1), (5,4), (10,7), (2,7), (4,6), (6,0), (8,4), (5,1), (6,3), (5,6), (10,8), (0,4), (2,8), (6,7), (8,1), (8,6), (7,4), (0,1), (0,6), (7,1), (6,8), (7,6), (10,4), (2,4), (10,1), (2,1), (10,6), (2,6), (6,4), (6,1), (6,6)]
def perm_p19_360 : List Nat := [4, 5, 8, 13, 9, 6, 7, 17, 10, 11, 12, 16, 18, 14, 15, 3, 0, 1, 2]
def reps_p19_360 : List (Nat × Nat) := [(16,14), (4,14), (16,6), (1,14), (16,12), (4,6), (4,12), (1,6), (1,12), (16,3), (11,14), (16,16), (4,3), (9,14), (11,6), (1,3), (11,12), (4,16), (1,16), (9,6), (9,12), (11,3), (11,16), (9,3), (9,16), (17,14), (5,14), (16,17), (16,0), (17,6), (17,12), (4,17), (5,6), (4,0), (5,12), (1,17), (1,0), (6,14), (16,18), (17,3), (5,3), (11,17), (11,0), (7,14), (16,7), (4,18), (17,16), (6,6), (1,18), (16,4), (6,12), (5,16), (9,17), (9,0), (15,14), (4,7), (7,6), (1,7), (4,4), (7,12), (14,14), (1,4), (15,6), (16,9), (15,12), (14,6), (14,12), (4,9), (1,9), (6,3), (11,18), (6,16), (7,3), (11,7), (9,18), (16,10), (3,14), (11,4), (16,11), (13,14), (15,3), (7,16), (9,7), (4,10), (0,14), (3,6), (9,4), (1,10), (4,11), (3,12), (15,16), (14,3), (13,6), (16,2), (1,11), (13,12), (11,9), (0,6), (14,16), (0,12), (4,2), (1,2), (9,9), (3,3), (11,10), (13,3), (11,11), (3,16), (0,3), (9,10), (13,16), (9,11), (11,2), (0,16), (9,2), (17,17), (17,0), (5,17), (5,0), (17,18), (5,18), (6,17), (6,0), (17,7), (17,4), (5,7), (7,17), (7,0), (5,4), (2,14), (16,5), (15,17), (15,0), (16,13), (16,15), (12,14), (4,5), (14,17), (17,9), (10,14), (2,6), (14,0), (1,5), (2,12), (5,9), (4,13), (4,15), (12,6), (1,13), (1,15), (12,12), (10,6), (10,12), (6,18), (7,18), (6,7), (6,4), (17,10), (18,14), (16,1), (17,11), (5,10), (15,18), (3,17), (3,0), (5,11), (13,17), (2,3), (13,0), (11,5), (7,7), (7,4), (18,6), (4,1), (14,18), (18,12), (0,17), (15,7), (8,14), (0,0), (11,13), (17,2), (11,15), (12,3), (2,16), (16,8), (6,9), (15,4), (5,2), (10,3), (9,5), (14,7), (12,16), (9,13), (14,4), (9,15), (4,8), (8,6), (7,9), (10,16), (8,12), (1,8), (15,9), (14,9), (6,10), (3,18), (18,3), (6,11), (13,18), (11,1), (7,10), (0,18), (18,16), (3,7), (7,11), (13,7), (3,4), (6,2), (9,1), (8,3), (13,4), (15,10), (11,8), (15,11), (0,7), (0,4), (8,16), (7,2), (14,10), (9,8), (14,11), (3,9), (15,2), (13,9), (0,9), (14,2), (3,10), (13,10), (3,11), (13,11), (0,10), (0,11), (3,2), (13,2), (0,2), (17,5), (5,5), (2,17), (2,0), (17,13), (17,15), (5,13), (5,15), (12,17), (12,0), (10,17), (10,0), (17,1), (18,17), (18,0), (5,1), (2,18), (6,5), (6,13), (6,15), (12,18), (2,7), (7,5), (17,8), (10,18), (8,17), (2,4), (5,8), (8,0), (15,5), (7,13), (7,15), (12,7), (12,4), (10,7), (10,4), (15,13), (15,15), (14,5), (2,9), (14,13), (14,15), (12,9), (10,9), (18,18), (6,1), (18,7), (7,1), (18,4), (8,18), (6,8), (2,10), (15,1), (3,5), (2,11), (13,5), (8,7), (7,8), (3,13), (3,15), (12,10), (14,1), (8,4), (13,13), (13,15), (0,5), (18,9), (12,11), (10,10), (10,11), (15,8), (2,2), (0,13), (0,15), (14,8), (12,2), (8,9), (10,2), (18,10), (3,1), (18,11), (13,1), (0,1), (8,10), (18,2), (3,8), (8,11), (13,8), (0,8), (8,2), (2,5), (2,13), (2,15), (12,5), (10,5), (12,13), (12,15), (10,13), (10,15), (18,5), (2,1), (18,13), (18,15), (12,1), (10,1), (8,5), (2,8), (8,13), (8,15), (12,8), (10,8), (18,1), (18,8), (8,1), (8,8)]
def perm_p31_960 : List Nat := [4, 2, 5, 6, 7, 8, 11, 14, 9, 10, 19, 15, 13, 22, 16, 17, 18, 21, 25, 20, 1, 26, 23, 24, 27, 28, 29, 30, 0, 3, 12]
def reps_p31_960 : List (Nat × Nat) := [(25,10), (25,7), (1,10), (1,7), (14,10), (14,7), (25,21), (28,10), (1,21), (28,7), (25,30), (14,21), (1,30), (14,30), (28,21), (28,30), (25,16), (1,16), (16,10), (14,16), (16,7), (25,3), (18,10), (1,3), (18,7), (14,3), (28,16), (16,21), (25,27), (25,4), (1,27), (4,10), (18,21), (28,3), (16,30), (14,27), (1,4), (4,7), (7,10), (7,7), (14,4), (18,30), (28,27), (4,21), (28,4), (7,21), (4,30), (7,30), (16,16), (18,16), (16,3), (18,3), (4,16), (16,27), (7,16), (16,4), (18,27), (4,3), (18,4), (7,3), (4,27), (7,27), (4,4), (7,4), (25,15), (25,25), (1,15), (1,25), (2,10), (14,15), (2,7), (14,25), (28,15), (28,25), (2,21), (19,10), (25,2), (2,30), (25,19), (19,7), (1,2), (5,10), (8,10), (1,19), (5,7), (14,2), (8,7), (14,19), (19,21), (28,2), (28,19), (5,21), (8,21), (19,30), (5,30), (8,30), (16,15), (2,16), (16,25), (25,26), (18,15), (1,26), (18,25), (14,26), (2,3), (25,0), (20,10), (1,0), (9,10), (20,7), (14,0), (9,7), (4,15), (28,26), (19,16), (2,27), (4,25), (7,15), (25,17), (7,25), (2,4), (5,16), (8,16), (1,17), (16,2), (28,0), (20,21), (16,19), (25,28), (10,10), (14,17), (9,21), (19,3), (10,7), (18,2), (1,28), (18,19), (20,30), (5,3), (8,3), (14,28), (9,30), (24,10), (24,7), (28,17), (19,27), (10,21), (19,4), (5,27), (28,28), (4,2), (8,27), (4,19), (5,4), (7,2), (8,4), (7,19), (10,30), (25,12), (25,9), (1,12), (1,9), (0,10), (14,12), (0,7), (14,9), (24,21), (25,6), (1,6), (23,10), (13,10), (24,30), (23,7), (13,7), (14,6), (28,12), (28,9), (0,21), (0,30), (28,6), (23,21), (13,21), (23,30), (13,30), (16,26), (20,16), (18,26), (9,16), (16,0), (18,0), (20,3), (9,3), (4,26), (16,17), (10,16), (7,26), (20,27), (18,17), (16,28), (9,27), (4,0), (20,4), (7,0), (9,4), (10,3), (25,11), (18,28), (27,10), (24,16), (1,11), (30,10), (27,7), (25,22), (30,7), (25,20), (14,11), (1,22), (1,20), (14,22), (14,20), (24,3), (4,17), (10,27), (7,17), (10,4), (4,28), (7,28), (0,16), (16,12), (16,9), (27,21), (28,11), (30,21), (18,12), (28,22), (18,9), (23,16), (28,20), (27,30), (13,16), (25,18), (24,27), (0,3), (16,6), (30,30), (24,4), (1,18), (22,10), (14,18), (18,6), (12,10), (22,7), (23,3), (12,7), (13,3), (4,12), (0,27), (4,9), (7,12), (0,4), (7,9), (28,18), (23,27), (22,21), (13,27), (4,6), (12,21), (23,4), (7,6), (13,4), (22,30), (12,30), (27,16), (30,16), (16,11), (16,22), (18,11), (27,3), (16,20), (30,3), (18,22), (18,20), (27,27), (30,27), (4,11), (27,4), (30,4), (7,11), (22,16), (16,18), (4,22), (12,16), (4,20), (7,22), (7,20), (18,18), (22,3), (12,3), (4,18), (22,27), (12,27), (7,18), (22,4), (12,4), (2,15), (2,25), (19,15), (19,25), (5,15), (8,15), (5,25), (2,2), (8,25), (2,19), (19,2), (19,19), (5,2), (8,2), (5,19), (8,19), (2,26), (20,15), (9,15), (20,25), (2,0), (9,25), (10,15), (2,17), (19,26), (10,25), (5,26), (8,26), (2,28), (19,0), (25,14), (20,2), (5,0), (20,19), (9,2), (8,0), (26,10), (9,19), (24,15), (1,14), (25,13), (25,24), (15,10), (26,7), (24,25), (14,14), (15,7), (1,13), (29,10), (1,24), (29,7), (14,13), (14,24), (19,17), (5,17), (8,17), (19,28), (10,2), (0,15), (10,19), (2,12), (0,25), (28,14), (2,9), (26,21), (15,21), (25,23), (5,28), (8,28), (28,13), (28,24), (17,10), (29,21), (23,15), (13,15), (1,23), (26,30), (17,7), (23,25), (2,6), (13,25), (15,30), (14,23), (29,30), (24,2), (24,19), (19,12), (17,21), (28,23), (19,9), (5,12), (5,9), (8,12), (0,2), (8,9), (17,30), (0,19), (19,6), (5,6), (23,2), (13,2), (8,6), (23,19), (13,19), (20,26), (9,26), (20,0), (9,0), (10,26), (20,17), (9,17), (27,15), (26,16), (30,15), (10,0), (27,25), (15,16), (16,14), (30,25), (2,11), (25,8), (20,28), (9,28), (29,16), (16,13), (3,10), (16,24), (1,8), (2,22), (18,14), (3,7), (26,3), (24,26), (2,20), (14,8), (15,3), (18,13), (18,24), (29,3), (6,10), (6,7), (24,0), (10,17), (17,16), (10,28), (26,27), (0,26), (28,8), (3,21), (4,14), (15,27), (16,23), (26,4), (19,11), (7,14), (25,1), (15,4), (29,27), (4,13), (22,15), (4,24), (20,12), (27,2), (20,9), (2,18), (27,19), (12,15), (9,12), (5,11), (3,30), (30,2), (18,23), (19,22), (7,13), (22,25), (0,0), (29,4), (17,3), (21,10), (23,26), (25,5), (9,9), (7,24), (8,11), (24,17), (13,26), (30,19), (6,21), (19,20), (12,25), (25,29), (21,7), (14,1), (1,5), (5,22), (8,22), (11,10), (5,20), (1,29), (8,20), (14,5), (24,28), (20,6), (11,7), (6,30), (23,0), (13,0), (14,29), (9,6), (17,27), (0,17), (28,1), (4,23), (10,12), (17,4), (10,9), (21,21), (7,23), (28,5), (0,28), (19,18), (28,29), (11,21), (23,17), (13,17), (21,30), (10,6), (5,18), (8,18), (22,2), (22,19), (23,28), (11,30), (12,2), (13,28), (12,19), (24,12), (24,9), (24,6), (0,12), (0,9), (23,12), (13,12), (23,9), (0,6), (13,9), (23,6), (13,6), (3,16), (27,26), (30,26), (16,8), (6,16), (18,8), (27,0), (20,11), (3,3), (30,0), (9,11), (20,22), (20,20), (9,22), (9,20), (6,3), (3,27), (27,17), (21,16), (4,8), (30,17), (3,4), (16,1), (7,8), (10,11), (11,16), (27,28), (16,5), (22,26), (6,27), (30,28), (18,1), (16,29), (12,26), (10,22), (21,3), (6,4), (10,20), (18,5), (20,18), (9,18), (18,29), (22,0), (11,3), (12,0), (24,11), (24,22), (24,20), (21,27), (4,1), (21,4), (7,1), (4,5), (11,27), (22,17), (4,29), (10,18), (7,5), (12,17), (27,12), (11,4), (27,9), (7,29), (30,12), (30,9), (0,11), (22,28), (12,28), (0,22), (0,20), (27,6), (23,11), (30,6), (13,11), (24,18), (23,22), (13,22), (23,20), (13,20), (0,18), (22,12), (22,9), (12,12), (12,9), (23,18), (13,18), (22,6), (12,6), (27,11), (30,11), (27,22), (27,20), (30,22), (30,20), (27,18), (30,18), (22,11), (12,11), (22,22), (22,20), (12,22), (12,20), (22,18), (12,18), (26,15), (15,15), (26,25), (2,14), (15,25), (29,15), (29,25), (2,13), (2,24), (17,15), (17,25), (2,23), (19,14), (26,2), (19,13), (19,24), (5,14), (26,19), (15,2), (8,14), (15,19), (5,13), (29,2), (5,24), (8,13), (8,24), (29,19), (19,23), (17,2), (17,19), (5,23), (8,23), (3,15), (26,26), (3,25), (15,26), (2,8), (29,26), (6,15), (26,0), (20,14), (6,25), (9,14), (15,0), (20,13), (20,24), (29,0), (9,13), (9,24), (17,26), (26,17), (21,15), (15,17), (19,8), (21,25), (2,1), (10,14), (29,17), (11,15), (3,2), (26,28), (5,8), (2,5), (17,0), (3,19), (8,8), (10,13), (11,25), (20,23), (10,24), (15,28), (2,29), (9,23), (29,28), (6,2), (6,19), (24,14), (24,13), (24,24), (17,17), (19,1), (10,23), (17,28), (19,5), (5,1), (21,2), (8,1), (26,12), (26,9), (21,19), (19,29), (15,12), (0,14), (15,9), (5,5), (8,5), (11,2), (5,29), (11,19), (8,29), (29,12), (0,13), (29,9), (0,24), (26,6), (23,14), (24,23), (13,14), (15,6), (23,13), (29,6), (23,24), (13,13), (13,24), (17,12), (17,9), (0,23), (17,6), (23,23), (13,23), (3,26), (20,8), (6,26), (3,0), (9,8), (6,0), (3,17), (21,26), (10,8), (3,28), (11,26), (6,17), (20,1), (21,0), (9,1), (27,14), (26,11), (30,14), (15,11), (20,5), (9,5), (6,28), (20,29), (11,0), (27,13), (27,24), (26,22), (9,29), (30,13), (29,11), (30,24), (26,20), (15,22), (24,8), (15,20), (29,22), (29,20), (21,17), (10,1), (11,17), (21,28), (10,5), (3,12), (3,9), (10,29), (0,8), (17,11), (27,23), (30,23), (11,28), (26,18), (17,22), (6,12), (17,20), (15,18), (6,9), (3,6), (22,14), (23,8), (13,8), (12,14), (24,1), (29,18), (22,13), (22,24), (12,13), (12,24), (24,5), (6,6), (24,29), (21,12), (21,9), (0,1), (17,18), (0,5), (11,12), (11,9), (0,29), (22,23), (12,23), (23,1), (21,6), (13,1), (23,5), (13,5), (11,6), (23,29), (13,29), (27,8), (3,11), (30,8), (3,22), (3,20), (6,11), (6,22), (6,20), (27,1), (30,1), (21,11), (27,5), (3,18), (30,5), (27,29), (22,8), (21,22), (11,11), (30,29), (12,8), (21,20), (11,22), (6,18), (11,20), (21,18), (22,1), (12,1), (11,18), (22,5), (12,5), (22,29), (12,29), (26,14), (15,14), (26,13), (26,24), (29,14), (15,13), (15,24), (29,13), (29,24), (17,14), (26,23), (15,23), (17,13), (17,24), (29,23), (17,23), (26,8), (3,14), (15,8), (3,13), (3,24), (29,8), (6,14), (6,13), (6,24), (17,8), (3,23), (26,1), (21,14), (15,1), (26,5), (21,13), (29,1), (21,24), (26,29), (15,5), (11,14), (6,23), (15,29), (29,5), (11,13), (11,24), (29,29), (17,1), (21,23), (17,5), (17,29), (11,23), (3,8), (6,8), (3,1), (21,8), (3,5), (3,29), (11,8), (6,1), (6,5), (6,29), (21,1), (21,5), (11,1), (21,29), (11,5), (11,29)]
def perm_p7_41 : List Nat := [0, 1, 2, 3, 4, 6, 5]
def reps_p7_41 : List (Nat × Nat) := [(1,3), (1,5), (4,3), (4,5), (1,6), (2,5), (1,0), (4,6), (0,3), (4,0), (0,5), (1,2), (6,5), (4,2), (2,6), (2,0), (1,4), (0,6), (5,3), (1,1), (0,0), (2,2), (3,5), (6,0), (4,1), (0,2), (6,2), (2,4), (5,6), (2,1), (5,0), (0,4), (3,0), (6,4), (0,1), (5,2), (3,2), (5,4), (3,4), (5,1), (3,1)]
def petrescuA : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0], [0, 1, 4, 5, 3, 3, 1], [0, 4, 1, 3, 5, 3, 1], [0, 5, 3, 1, 4, 1, 3], [0, 3, 5, 4, 1, 1, 3], [0, 3, 3, 1, 1, 4, 5], [0, 1, 1, 3, 3, 5, 4]]
def petrescuPerm : List Nat := [0, 1, 2, 3, 5, 4, 6]
def petrescuCol (c : Nat) : List Zeta6 :=
  (List.range 7).map (fun r => Zeta6.powMod6 ((petrescuA.getD r []).getD c 0))
def checkPetrescuHadamard : Bool :=
  (List.range 7).all fun c1 =>
    (List.range 7).all fun c2 =>
      let ip := Zeta6.hermDot (petrescuCol c1) (petrescuCol c2)
      if c1 == c2 then ip == ⟨7, 0⟩ else ip == Zeta6.zero
def petrescuRaySig (i j : Nat) : List Int :=
  let raw := (List.range 7).map fun r =>
    let a := (petrescuA.getD r []).getD i 0
    let b := (petrescuA.getD (petrescuPerm.getD r 0) []).getD j 0
    ((a + 6 - b % 6) % 6 : Int)
  let e0 := raw.getD 0 0
  raw.map (fun e => (e + 6 - e0) % 6)
def reps_petrescu_45 : List (Nat × Nat) := [(0,0), (2,2), (3,3), (6,6), (4,5), (1,6), (6,1), (5,4), (6,0), (3,2), (2,4), (0,3), (2,5), (1,0), (3,5), (1,3), (4,1), (5,6), (4,6), (6,3), (3,4), (5,1), (0,2), (2,6), (0,4), (5,0), (1,2), (2,1), (0,5), (4,0), (5,3), (2,0), (1,5), (4,3), (3,6), (6,4), (6,5), (1,4), (3,1), (0,1), (5,2), (3,0), (4,2), (2,3), (0,6)]
def znSub (n a b : Nat) : Nat := (a + n - b % n) % n
def znNeg (n a : Nat) : Nat := (n - a % n) % n
def f32Add (a b : Nat) : Nat := (((a / 3) + (b / 3)) % 3) * 3 + (((a % 3) + (b % 3)) % 3)
def f32Neg (a : Nat) : Nat := ((3 - (a / 3) % 3) % 3) * 3 + ((3 - (a % 3) % 3) % 3)
def f32Sub (a b : Nat) : Nat := f32Add a (f32Neg b)
def checkZnIntMCISQLS (n scale : Nat) (M : List (List Int)) : Bool :=
  let m := n - 1
  let s2 : Int := (scale : Int) * (scale : Int)
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d 1 == 0
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := znNeg n d
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := znSub n r d
        (M.getD (d2 - 1) []).getD (r2 - 1) 0 == (M.getD (d - 1) []).getD (r - 1) 0
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := intDot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == 0
  diagOk && symOk && orthoOk
def znCellVecInt (n scale : Nat) (M : List (List Int)) (i j : Nat) : List Int :=
  if i == j then (List.range n).map (fun k => if k == i then (scale : Int) else 0)
  else
    let d := znSub n j i
    (List.range n).map fun k =>
      let r := znSub n k i
      if r == 0 then 0 else (M.getD (d - 1) []).getD (r - 1) 0
def upperTriCheck (n : Nat) (cells : List (Nat × Nat)) : Bool :=
  cells.length == n * (n + 1) / 2 &&
  cells.all (fun (i, j) => i ≤ j && j < n)
def checkZSqrtMCISQLS (dVal : Int) (n scale : Nat) (epsInvol : Int)
    (subFn negFn : Nat → Nat → Nat) (M : List (List (ZSqrt dVal))) : Bool :=
  let m := n - 1
  let s2 : ZSqrt dVal := ⟨(scale : Int) * (scale : Int), 0⟩
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d ⟨1, 0⟩ == ZSqrt.zero
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := negFn d 0
    let sgn : ZSqrt dVal := if d == d2 then ⟨epsInvol, 0⟩ else ZSqrt.one
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := subFn r d
        (M.getD (d2 - 1) []).getD (r2 - 1) ZSqrt.zero == sgn * ((M.getD (d - 1) []).getD (r - 1) ZSqrt.zero)
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := ZSqrt.dot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == ZSqrt.zero
  diagOk && symOk && orthoOk
def groupCellVecZSqrt (dVal : Int) (n scale : Nat) (subFn : Nat → Nat → Nat)
    (M : List (List (ZSqrt dVal))) (i j : Nat) : List (ZSqrt dVal) :=
  if i == j then (List.range n).map (fun k => if k == i then ⟨(scale : Int), 0⟩ else ZSqrt.zero)
  else
    let d := subFn j i
    (List.range n).map fun k =>
      let r := subFn k i
      if r == 0 then ZSqrt.zero else (M.getD (d - 1) []).getD (r - 1) ZSqrt.zero
def mat_mc7_half : List (List Int) := [[0, 1, 1, -1, 0, 1], [-1, 0, 0, 1, 1, 1], [1, 0, 0, 1, -1, 1], [1, -1, 1, 0, 1, 0], [0, 1, 1, 1, 0, -1], [1, 1, -1, 0, 1, 0]]
def cells_mc7_half : List (Nat × Nat) := [(6,6), (5,5), (4,4), (3,3), (1,5), (0,1), (0,5), (2,2), (0,4), (0,2), (0,3), (2,3), (0,6), (4,6), (1,1), (2,5), (4,5), (3,6), (3,4), (1,3), (1,6), (2,6), (1,2), (1,4), (5,6), (2,4), (3,5), (0,0)]
def mat_mc7_quarter : List (List Int) := [[0, -1, 2, 1, 3, -1], [-1, 0, -3, 1, 1, -2], [2, 3, 0, -1, 1, -1], [-1, 1, -1, 0, 2, 3], [-3, 1, 1, -2, 0, -1], [-1, 2, 1, 3, -1, 0]]
def cells_mc7_quarter : List (Nat × Nat) := [(6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,6), (0,4), (0,2), (0,3), (0,5), (1,1), (5,6), (2,4), (2,5), (3,6), (1,4), (1,2), (1,6), (3,5), (3,4), (1,3), (4,5), (2,6), (4,6), (2,3), (1,5), (0,0)]
def mat_mc8_zsqrt2 : List (List (ZSqrt 2)) := [[⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩], [⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], [⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩], [⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], [⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩], [⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩], [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]]
def cells_mc8_zsqrt2 : List (Nat × Nat) := [(7,7), (6,6), (5,5), (4,4), (1,5), (2,4), (0,1), (1,6), (3,3), (0,4), (1,3), (0,7), (0,5), (2,2), (4,5), (3,7), (0,6), (2,5), (0,2), (6,7), (4,6), (2,3), (0,3), (4,7), (1,1), (3,4), (2,6), (5,7), (1,4), (1,7), (5,6), (3,5), (1,2), (2,7), (3,6), (0,0)]
def mat_mc9_golden : List (List (ZSqrt 5)) := [[⟨0, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩], [⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩], [⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩], [⟨1, 1⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩], [⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩], [⟨2, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩], [⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩], [⟨1, -1⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩]]
def cells_mc9_golden : List (Nat × Nat) := [(8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,8), (0,7), (0,4), (0,3), (0,2), (0,5), (0,6), (1,1), (4,7), (1,5), (1,3), (5,8), (2,7), (6,8), (2,6), (3,4), (3,8), (1,6), (1,7), (2,3), (4,5), (4,6), (2,5), (7,8), (4,8), (5,6), (5,7), (3,6), (1,2), (1,8), (1,4), (2,4), (6,7), (2,8), (3,5), (3,7), (0,0)]
def mat_mc11_third : List (List Int) := [[0, 1, 1, 1, -1, 1, 1, -1, -1, 1], [1, 0, -1, 1, 1, -1, 1, -1, 1, 1], [1, -1, 0, -1, -1, 1, 1, 1, 1, 1], [1, 1, -1, 0, 1, 1, 1, 1, -1, -1], [-1, 1, -1, 1, 0, 1, -1, 1, 1, 1], [1, -1, 1, 1, 1, 0, -1, 1, -1, 1], [1, 1, 1, 1, -1, -1, 0, 1, 1, -1], [-1, -1, 1, 1, 1, 1, 1, 0, 1, -1], [-1, 1, 1, -1, 1, -1, 1, 1, 0, 1], [1, 1, 1, -1, 1, 1, -1, -1, 1, 0]]
def cells_mc11_third : List (Nat × Nat) := [(10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,9), (0,3), (0,5), (0,6), (0,2), (0,8), (0,4), (0,10), (0,7), (1,1), (6,9), (4,9), (3,5), (3,7), (8,10), (4,5), (6,7), (2,10), (2,8), (2,3), (2,9), (5,7), (4,10), (6,8), (3,9), (7,8), (4,6), (5,10), (1,8), (1,5), (1,6), (1,10), (1,2), (1,4), (1,7), (1,3), (1,9), (7,10), (4,8), (5,6), (3,4), (3,10), (7,9), (8,9), (2,6), (2,7), (2,5), (2,4), (5,9), (9,10), (3,8), (3,6), (6,10), (4,7), (5,8), (0,0)]
def mat_mc11_fifth : List (List Int) := [[0, 2, 0, 1, -1, -1, -1, 1, 0, 4], [-1, 0, -1, 4, 1, 0, 0, 1, 2, -1], [1, 1, 0, -1, 0, 2, -1, 4, 0, -1], [0, -1, 0, 0, 1, -1, 4, 2, -1, 1], [0, -1, -1, 0, 0, 4, 1, -1, 1, 2], [4, 1, -1, 1, 2, 0, 0, -1, -1, 0], [1, -1, 4, 2, -1, 1, 0, 0, -1, 0], [-1, 0, 2, -1, 4, 0, -1, 0, 1, 1], [-1, 4, 1, 0, 0, 1, 2, -1, 0, -1], [2, 0, 1, -1, -1, -1, 1, 0, 4, 0]]
def cells_mc11_fifth : List (Nat × Nat) := [(10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (1,8), (0,4), (0,5), (5,7), (0,1), (1,7), (2,2), (0,9), (8,9), (0,7), (0,8), (2,5), (3,10), (0,2), (0,3), (4,10), (4,6), (6,9), (0,10), (2,3), (0,6), (1,1), (5,9), (8,10), (4,7), (3,8), (7,8), (4,5), (2,6), (4,9), (6,10), (7,10), (1,4), (1,9), (2,8), (1,5), (2,9), (6,8), (1,10), (1,3), (3,4), (5,6), (2,10), (3,9), (6,7), (3,5), (2,7), (2,4), (3,7), (5,8), (1,6), (9,10), (3,6), (1,2), (5,10), (7,9), (4,8), (0,0)]
def mat_mc17 : List (List Int) := [[0, -5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5], [7, 0, -4, -5, -3, 2, -7, 4, 1, 1, 4, -7, 2, -3, -5, -4], [-7, -7, 0, -3, 1, -5, -4, 4, 2, 7, 2, 4, -4, -5, 1, -3], [1, 7, 1, 0, 4, -4, -7, -5, 2, -3, -3, 2, -5, -7, -4, 4], [-3, 4, 4, -3, 0, -4, 2, 1, -7, -5, 7, -5, -7, 1, 2, -4], [2, -7, 7, -7, 2, 0, 4, -3, -4, 1, -5, -5, 1, -4, -3, 4], [1, -4, 2, 2, -4, 1, 0, -7, -3, -5, 4, 7, 4, -5, -3, -7], [2, 1, -3, 7, -3, 1, 2, 0, -5, 4, -7, -4, -4, -7, 4, -5], [-5, 4, -7, -4, -4, -7, 4, -5, 0, 2, 1, -3, 7, -3, 1, 2], [-7, -3, -5, 4, 7, 4, -5, -3, -7, 0, 1, -4, 2, 2, -4, 1], [4, -3, -4, 1, -5, -5, 1, -4, -3, 4, 0, 2, -7, 7, -7, 2], [-4, 2, 1, -7, -5, 7, -5, -7, 1, 2, -4, 0, -3, 4, 4, -3], [4, -4, -7, -5, 2, -3, -3, 2, -5, -7, -4, 4, 0, 1, 7, 1], [-3, 1, -5, -4, 4, 2, 7, 2, 4, -4, -5, 1, -3, 0, -7, -7], [-4, -5, -3, 2, -7, 4, 1, 1, 4, -7, 2, -3, -5, -4, 0, 7], [-5, 2, 4, 1, -7, -3, -4, 7, -4, -3, -7, 1, 4, 2, -5, 0]]
def cells_mc17 : List (Nat × Nat) := [(16,16), (15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,7), (0,4), (0,6), (0,8), (0,5), (0,14), (0,13), (0,11), (0,12), (0,15), (0,9), (0,16), (0,2), (0,10), (0,3), (1,1), (9,14), (12,13), (7,13), (12,15), (4,10), (6,16), (2,5), (6,15), (1,11), (1,14), (8,10), (3,8), (2,11), (7,9), (4,5), (3,16), (11,13), (5,16), (5,9), (2,3), (2,7), (3,13), (4,6), (8,12), (1,10), (1,12), (10,15), (7,16), (4,14), (6,9), (14,15), (8,11), (5,14), (4,16), (2,8), (6,10), (12,14), (3,12), (13,16), (1,13), (1,4), (7,11), (10,11), (9,15), (8,15), (3,5), (6,7), (2,9), (7,15), (6,8), (9,10), (4,11), (2,10), (12,16), (5,8), (10,13), (2,6), (10,16), (2,14), (5,15), (11,16), (2,12), (8,14), (1,3), (1,5), (1,7), (1,6), (13,14), (9,11), (3,4), (9,12), (3,9), (7,8), (3,15), (5,13), (4,7), (14,16), (4,12), (6,13), (11,15), (7,12), (7,14), (8,16), (15,16), (9,13), (3,6), (5,11), (1,9), (1,2), (13,15), (3,10), (11,14), (2,4), (6,12), (5,10), (4,8), (3,14), (4,15), (6,11), (8,9), (10,12), (3,11), (4,13), (2,13), (5,7), (5,6), (4,9), (1,16), (1,8), (1,15), (2,15), (7,10), (11,12), (9,16), (5,12), (3,7), (6,14), (8,13), (10,14), (2,16), (0,0)]
def mat_mc19 : List (List Int) := [[0, -3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3], [-3, 0, -5, -3, -7, -1, 3, 3, 7, -5, -5, 7, 3, 3, -1, -7, -3, -5], [3, 3, 0, 7, -7, -3, -5, -5, -1, 3, -3, 3, -1, -5, -5, -3, -7, 7], [-5, -3, -5, 0, 7, -5, 3, -3, 3, -7, -1, -1, -7, 3, -3, 3, -5, 7], [3, -7, -7, 3, 0, -5, -5, 3, -1, -3, 7, -3, 7, -3, -1, 3, -5, -5], [3, 3, -3, 3, 3, 0, -1, 7, -5, -7, -5, -3, -3, -5, -7, -5, 7, -1], [-5, -1, 7, 7, -1, -5, 0, -7, 3, -5, 3, -3, -3, -3, 3, -5, 3, -7], [-7, -5, -1, -3, -1, -5, -7, 0, 3, 7, -3, -5, 3, 3, -5, -3, 7, 3], [-1, -5, 3, -5, -5, 3, -5, -1, 0, -3, 3, 7, -7, -3, -7, 7, 3, -3], [-3, 3, 7, -7, -3, -7, 7, 3, -3, 0, -1, -5, 3, -5, -5, 3, -5, -1], [3, 7, -3, -5, 3, 3, -5, -3, 7, 3, 0, -7, -5, -1, -3, -1, -5, -7], [-7, 3, -5, 3, -3, -3, -3, 3, -5, 3, -7, 0, -5, -1, 7, 7, -1, -5], [-1, 7, -5, -7, -5, -3, -3, -5, -7, -5, 7, -1, 0, 3, 3, -3, 3, 3], [-5, -5, 3, -1, -3, 7, -3, 7, -3, -1, 3, -5, -5, 0, 3, -7, -7, 3], [7, -5, 3, -3, 3, -7, -1, -1, -7, 3, -3, 3, -5, 7, 0, -5, -3, -5], [7, -7, -3, -5, -5, -1, 3, -3, 3, -1, -5, -5, -3, -7, 7, 0, 3, 3], [-5, -3, -7, -1, 3, 3, 7, -5, -5, 7, 3, 3, -1, -7, -3, -5, 0, -3], [-3, -1, 3, -5, 7, 3, -7, -5, -3, -5, -7, 3, 7, -5, 3, -1, -3, 0]]
def cells_mc19 : List (Nat × Nat) := [(18,18), (17,17), (16,16), (15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,13), (0,9), (0,5), (0,10), (0,2), (0,18), (0,6), (0,3), (0,11), (0,7), (0,4), (0,17), (0,14), (0,16), (0,15), (0,12), (0,8), (1,1), (5,17), (12,18), (13,15), (10,13), (16,17), (4,9), (1,7), (1,11), (8,12), (10,15), (2,3), (5,16), (8,18), (2,14), (6,9), (3,14), (7,11), (4,6), (4,18), (12,13), (3,11), (10,14), (2,9), (9,14), (7,12), (3,8), (6,16), (5,13), (3,13), (4,11), (10,17), (3,7), (15,16), (9,18), (8,15), (3,16), (2,11), (8,11), (12,16), (5,9), (9,12), (4,17), (4,8), (5,12), (11,15), (5,7), (7,10), (3,4), (11,16), (1,9), (1,15), (1,14), (1,2), (1,10), (1,18), (1,17), (17,18), (5,10), (4,15), (6,14), (5,18), (6,13), (6,8), (2,15), (2,18), (7,14), (7,13), (12,14), (8,16), (2,17), (2,4), (13,16), (9,10), (6,12), (8,17), (5,14), (3,6), (11,13), (6,7), (10,18), (15,17), (8,10), (14,15), (2,6), (3,9), (7,15), (12,17), (4,5), (13,17), (9,16), (4,14), (7,17), (3,10), (1,16), (1,6), (1,3), (1,13), (6,18), (11,14), (2,12), (6,17), (4,12), (8,14), (3,18), (10,11), (4,7), (16,18), (9,11), (13,18), (5,15), (2,7), (12,15), (5,8), (8,9), (2,13), (5,11), (10,16), (7,16), (15,18), (4,13), (2,5), (11,17), (10,12), (14,18), (5,6), (7,8), (9,17), (6,11), (2,16), (6,10), (11,18), (8,13), (3,15), (2,8), (1,5), (1,12), (1,4), (1,8), (14,16), (9,13), (13,14), (3,12), (2,10), (7,9), (3,5), (14,17), (6,15), (4,10), (7,18), (9,15), (11,12), (3,17), (4,16), (0,0)]
def checkZBiQuad2_113MCISQLS (n : Nat) (normSq : Int) (epsInvol : Int)
    (M : List (List ZBiQuad2_113)) : Bool :=
  let m := n - 1
  let s2 : ZBiQuad2_113 := ZBiQuad2_113.ofInt normSq
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d ZBiQuad2_113.one == ZBiQuad2_113.zero
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := znNeg n d
    let sgn : ZBiQuad2_113 := if d == d2 then ZBiQuad2_113.ofInt epsInvol else ZBiQuad2_113.one
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := znSub n r d
        (M.getD (d2 - 1) []).getD (r2 - 1) ZBiQuad2_113.zero ==
          sgn * ((M.getD (d - 1) []).getD (r - 1) ZBiQuad2_113.zero)
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := ZBiQuad2_113.dot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == ZBiQuad2_113.zero
  diagOk && symOk && orthoOk
def znCellVecZBiQuad2_113 (n : Nat) (diagVal : ZBiQuad2_113)
    (M : List (List ZBiQuad2_113)) (i j : Nat) : List ZBiQuad2_113 :=
  if i == j then (List.range n).map (fun k => if k == i then diagVal else ZBiQuad2_113.zero)
  else
    let d := znSub n j i
    (List.range n).map fun k =>
      let r := znSub n k i
      if r == 0 then ZBiQuad2_113.zero else (M.getD (d - 1) []).getD (r - 1) ZBiQuad2_113.zero
def mat_mc16_biquad : List (List ZBiQuad2_113) := [[⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 16⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩], [⟨0, 0, 20, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 10, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -20, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩], [⟨0, 0, 0, 0⟩, ⟨72, 31, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-63, 100, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-72, -144, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨63, -100, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 12, 3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 12, -3⟩], [⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -16⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -16⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 12, 3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 12, -3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 12⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨-63, 100, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-72, -144, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨63, -100, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨72, 31, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -15⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -15, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 10, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -20, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 20, 0⟩], [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 16⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, 4⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 9⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, -9, -4⟩, ⟨0, 0, 0, 0⟩]]
def cells_mc16_biquad : List (Nat × Nat) := [(15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (3,11), (3,14), (0,3), (6,8), (7,7), (2,10), (2,13), (2,15), (5,7), (6,6), (1,9), (1,12), (1,14), (4,6), (5,5), (0,8), (0,11), (0,13), (3,5), (4,4), (8,9), (6,13), (8,14), (0,6), (6,11), (7,15), (8,11), (0,1), (5,14), (12,13), (2,9), (4,5), (1,10), (0,14), (4,10), (2,12), (10,15), (2,7), (4,7), (12,15), (10,12), (2,4), (3,3), (5,9), (1,13), (1,5), (9,13), (7,8), (5,12), (7,13), (5,15), (5,10), (6,14), (7,10), (0,15), (4,13), (11,12), (1,8), (3,4), (0,9), (13,15), (3,9), (1,11), (9,14), (1,6), (3,6), (11,14), (9,11), (1,3), (2,2), (4,8), (0,12), (0,4), (8,12), (6,7), (4,11), (6,12), (4,14), (4,9), (5,13), (6,9), (14,15), (3,12), (10,11), (0,7), (2,3), (8,15), (12,14), (2,8), (0,10), (8,13), (0,5), (2,5), (10,13), (8,10), (0,2), (1,1), (3,7), (11,15), (3,15), (7,11), (5,6), (3,10), (5,11), (3,13), (3,8), (4,12), (5,8), (13,14), (2,11), (9,10), (6,15), (1,2), (7,14), (11,13), (1,7), (9,15), (7,12), (4,15), (1,4), (9,12), (7,9), (1,15), (0,0), (2,6), (10,14), (2,14), (6,10)]
def checkZCubic13MCISQLS (n scale : Nat) (M : List (List ZCubic13)) : Bool :=
  let m := n - 1
  let s2 : ZCubic13 := ZCubic13.ofInt ((scale : Int) * (scale : Int))
  let diagOk := (List.range m).all fun d => (M.getD d []).getD d ZCubic13.one == ZCubic13.zero
  let symOk := (List.range m).all fun d0 =>
    let d := d0 + 1
    let d2 := znNeg n d
    (List.range m).all fun r0 =>
      let r := r0 + 1
      if r == d then true
      else
        let r2 := znSub n r d
        (M.getD (d2 - 1) []).getD (r2 - 1) ZCubic13.zero ==
          (M.getD (d - 1) []).getD (r - 1) ZCubic13.zero
  let orthoOk := (List.range m).all fun d1 =>
    (List.range m).all fun d2 =>
      let ip := ZCubic13.dot (M.getD d1 []) (M.getD d2 [])
      if d1 == d2 then ip == s2 else ip == ZCubic13.zero
  diagOk && symOk && orthoOk
def znCellVecZCubic13 (n scale : Nat) (M : List (List ZCubic13)) (i j : Nat) : List ZCubic13 :=
  if i == j then (List.range n).map (fun k => if k == i then ZCubic13.ofInt (scale : Int) else ZCubic13.zero)
  else
    let d := znSub n j i
    (List.range n).map fun k =>
      let r := znSub n k i
      if r == 0 then ZCubic13.zero else (M.getD (d - 1) []).getD (r - 1) ZCubic13.zero
def inv13 : List Nat := [0, 1, 7, 9, 10, 8, 11, 2, 5, 3, 4, 6, 12]
def f13_cubic : List ZCubic13 := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨13, 4, -1⟩, ⟨39, -26, 3⟩, ⟨-26, 16, -2⟩, ⟨0, -10, 2⟩, ⟨0, 4, 0⟩, ⟨0, 24, -4⟩, ⟨0, 4, 0⟩, ⟨0, -10, 2⟩, ⟨-26, 16, -2⟩, ⟨39, -26, 3⟩, ⟨13, 4, -1⟩]
def mat_mc13_cubic : List (List ZCubic13) :=
  (List.range 12).map fun d0 =>
    let d := d0 + 1
    let invd := inv13.getD d 0
    (List.range 12).map fun r0 =>
      let r := r0 + 1
      f13_cubic.getD ((r * invd) % 13) ZCubic13.zero
def cells_mc13_cubic : List (Nat × Nat) := [(12,12), (11,11), (10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,11), (0,5), (0,3), (0,8), (0,2), (0,7), (0,12), (0,4), (0,10), (0,6), (0,9), (1,1), (2,5), (3,9), (5,6), (7,11), (1,9), (1,3), (4,10), (7,8), (10,12), (8,11), (2,6), (4,12), (2,9), (8,10), (6,10), (3,5), (4,11), (3,7), (8,9), (1,6), (1,11), (2,12), (4,5), (7,12), (2,11), (3,10), (1,12), (6,7), (4,9), (5,8), (3,8), (6,12), (4,8), (9,11), (1,2), (1,7), (3,6), (2,4), (5,10), (5,9), (11,12), (7,10), (3,4), (5,7), (6,11), (2,8), (3,12), (9,12), (5,11), (1,10), (1,4), (9,10), (2,7), (6,8), (7,9), (10,11), (5,12), (4,6), (1,5), (1,8), (8,12), (2,10), (6,9), (2,3), (4,7), (3,11), (0,0)]
def inv23 : List Nat := [0, 1, 12, 8, 6, 14, 4, 10, 3, 18, 7, 21, 2, 16, 5, 20, 13, 19, 9, 17, 15, 11, 22]
def f23_zsqrt2 : List (ZSqrt 2) := [⟨0, 0⟩, ⟨0, 0⟩, ⟨1, -2⟩, ⟨-3, 2⟩, ⟨-3, 0⟩, ⟨3, -3⟩, ⟨1, 4⟩, ⟨3, 5⟩, ⟨-1, -2⟩, ⟨5, 0⟩, ⟨7, -1⟩, ⟨-3, -2⟩, ⟨3, -2⟩, ⟨-3, -2⟩, ⟨7, -1⟩, ⟨5, 0⟩, ⟨-1, -2⟩, ⟨3, 5⟩, ⟨1, 4⟩, ⟨3, -3⟩, ⟨-3, 0⟩, ⟨-3, 2⟩, ⟨1, -2⟩]
def mat_mc23_zsqrt2 : List (List (ZSqrt 2)) :=
  (List.range 22).map fun d0 =>
    let d := d0 + 1
    let invd := inv23.getD d 0
    (List.range 22).map fun r0 =>
      let r := r0 + 1
      f23_zsqrt2.getD ((r * invd) % 23) ZSqrt.zero
def cells_mc23_zsqrt2 : List (Nat × Nat) := [(22,22), (21,21), (20,20), (19,19), (18,18), (17,17), (16,16), (15,15), (14,14), (13,13), (12,12), (11,11), (10,10), (9,9), (8,8), (7,7), (6,6), (5,5), (4,4), (3,3), (0,1), (2,2), (0,12), (0,22), (0,13), (0,3), (0,9), (0,4), (0,17), (0,14), (0,11), (0,8), (0,2), (0,15), (0,6), (0,21), (0,16), (0,19), (0,10), (0,18), (0,20), (0,7), (0,5), (1,1), (5,10), (2,4), (11,22), (5,14), (21,22), (6,12), (13,18), (15,19), (1,12), (1,2), (8,16), (10,20), (11,17), (4,8), (7,15), (9,16), (9,18), (3,6), (3,13), (7,14), (19,21), (17,20), (8,19), (14,18), (15,16), (12,22), (7,8), (12,17), (4,21), (14,16), (10,18), (13,20), (4,15), (5,9), (6,11), (1,21), (1,11), (2,22), (6,20), (3,10), (7,9), (2,19), (5,13), (3,17), (9,19), (8,22), (16,21), (3,14), (15,18), (2,17), (4,11), (9,20), (1,15), (1,20), (7,13), (4,14), (11,13), (5,6), (12,19), (3,22), (17,18), (10,12), (2,7), (6,21), (5,8), (10,16), (8,11), (3,7), (4,5), (12,15), (2,14), (4,17), (6,14), (8,10), (1,7), (1,10), (16,20), (9,17), (5,12), (18,19), (3,21), (6,19), (13,15), (9,21), (16,22), (11,18), (2,20), (13,22), (3,16), (4,6), (11,15), (17,19), (8,13), (5,11), (11,12), (10,13), (10,15), (9,14), (10,22), (7,20), (6,9), (7,22), (3,20), (12,18), (2,3), (1,22), (1,13), (1,16), (8,15), (14,21), (4,18), (2,21), (5,18), (5,19), (8,12), (20,21), (14,17), (2,9), (7,16), (4,19), (6,17), (2,18), (7,11), (4,13), (6,8), (14,22), (5,21), (11,14), (19,20), (9,12), (3,8), (10,21), (10,19), (2,13), (1,18), (1,9), (5,22), (15,17), (12,16), (3,4), (7,17), (6,16), (15,20), (10,11), (4,12), (5,17), (3,9), (2,6), (14,20), (12,13), (17,21), (13,16), (5,15), (2,16), (20,22), (14,19), (1,8), (1,3), (11,19), (7,21), (7,10), (15,22), (4,9), (8,18), (6,18), (18,22), (4,10), (2,10), (3,19), (13,19), (11,16), (7,12), (16,17), (1,14), (1,5), (6,15), (18,21), (12,14), (6,7), (3,15), (9,11), (8,17), (4,20), (8,20), (2,5), (13,21), (9,22), (7,19), (15,21), (16,18), (11,20), (9,13), (5,7), (2,12), (8,9), (1,4), (1,6), (11,21), (10,17), (17,22), (3,18), (2,8), (6,13), (5,20), (19,22), (4,16), (10,14), (14,15), (3,12), (12,20), (13,14), (13,17), (6,22), (8,21), (18,20), (6,10), (5,16), (1,17), (1,19), (3,5), (4,7), (16,19), (8,14), (2,11), (4,22), (7,18), (3,11), (2,15), (12,21), (9,10), (9,15), (0,0)]
def tampered_mc7_half : List (List Int) :=
  match mat_mc7_half with
  | r0 :: rest => (r0.set 1 (-1)) :: rest
  | [] => []
def tampered_mc16_biquad : List (List ZBiQuad2_113) :=
  match mat_mc16_biquad with
  | r0 :: rest => (r0.set 2 ⟨0, 0, 0, -16⟩) :: rest
  | [] => []
def tampered_mc13_cubic : List (List ZCubic13) :=
  match mat_mc13_cubic with
  | r0 :: rest => (r0.set 1 ⟨13, 4, 1⟩) :: rest
  | [] => []
end
end QlsFrontier
namespace Challenge
open QlsFrontier
@[expose] public section
abbrev Stmt_isqls4_impossible : Prop :=
  ∀ {R : Type} (F : PositiveDefiniteField R) (Q : Fin 4 → Fin 4 → Fin 4 → R),
    ¬ IsISQLS F.toExactScalarRing Q
abbrev Stmt_z5_covariant_isqls5_classical : Prop :=
  ∀ {R : Type} (F : PositiveDefiniteField R) (M : Fin 5 → Fin 5 → R) (eps : Fin 5 → R),
    (∀ d, d ≠ z5Group.zero → M d z5Group.zero = F.zero) →
    (∀ d, d ≠ z5Group.zero → M d d = F.zero) →
    (∀ d1 d2, d1 ≠ z5Group.zero → d2 ≠ z5Group.zero →
      innerProd F.toExactScalarRing (M d1) (M d2) = kronecker F.toExactScalarRing d1 d2) →
    (∀ d, eps d ≠ F.zero) →
    (∀ d r, d ≠ z5Group.zero → M (z5Group.neg d) (z5Group.sub r d) = F.mul (eps d) (M d r)) →
    ∀ i j : Fin 5,
      SameRay F.toExactScalarRing
        (groupCovariantQLS F.toExactScalarRing z5Group M i j)
        (stdBasis F.toExactScalarRing ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩)
abbrev Stmt_bjorck_non_cyclotomic : Prop :=
  ∀ (m : Nat), m ≥ 1 → ∀ (k : Nat), k ≥ 1 →
    (bjorckCD m k).1 ≠ 0 ∧ (bjorckCD m k).1 % ((m : Int) + 1) = 1
abbrev Stmt_bjorck_alpha_pow_ne_one : Prop :=
  (∀ {R : Type} (S : ExactScalarRing R) (m : Nat), m ≥ 1 → ∀ (α : R),
    S.mul (S.intCast ((m : Int) + 1)) (S.mul α α) =
      S.add (S.mul (S.intCast (-(2 * (m : Int) + 1))) α) (S.intCast (-((m : Int) + 1))) →
    (∀ c d : Int, S.add (S.mul (S.intCast c) α) (S.intCast d) = S.zero → c = 0 ∧ d = 0) →
    ∀ k : Nat, k ≥ 1 → S.ringPow α k ≠ S.one) ∧
  (∀ {R : Type} (S : ExactScalarRing R) (m : Nat) (α : R),
    S.mul (S.intCast ((m : Int) + 1)) (S.add α (S.conj α)) = S.intCast (-(2 * (m : Int) + 1)) →
    S.add (S.add (S.add (S.intCast ((m : Int) + 1)) (S.mul (S.intCast ((m : Int) + 1)) α))
                 (S.mul (S.intCast ((m : Int) + 1)) (S.conj α)))
          (S.intCast (m : Int)) = S.zero) ∧
  (checkPaleyAutocorr 7 = true ∧ checkPaleyAutocorr 11 = true ∧
   checkPaleyAutocorr 19 = true ∧ checkPaleyAutocorr 23 = true ∧
   checkPaleyAutocorr 31 = true)
abbrev Stmt_hadamard_schur_isQLS : Prop :=
  ∀ {R : Type} (S : ExactScalarRing R) {n : Nat} (invSqrtN : R)
    (H1 H2 : Fin n → Fin n → R) (perm permInv : Fin n → Fin n),
    (∀ r, permInv (perm r) = r) → (∀ r, perm (permInv r) = r) →
    IsComplexHadamard S invSqrtN H1 → IsComplexHadamard S invSqrtN H2 →
    IsQLS S (schurQLS S invSqrtN H1 H2 perm)
abbrev Stmt_dual_punctured_odd_order : Prop :=
  ∀ {R : Type} (S : ExactScalarRing R) (m : Nat) (hm : m ≥ 2)
    (A : Fin (m - 1) → Fin (m - 1) → Fin (m - 1) → R)
    (P : (i j : Fin m) → i ≠ j → Fin (m - 1) → R)
    (Q1 Q2 : Fin m → Fin m → Fin m → R),
    IsQLS S A → IsPOA S m P → IsQLS S Q1 → IsQLS S Q2 →
    (∀ j : Fin m, Q1 ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm⟩ j = stdBasis S j) →
    (∀ j : Fin m, Q2 ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm⟩ j = stdBasis S j) →
    IsQLS S (dualPuncturedBlock S m hm A P Q1 Q2)
abbrev Stmt_dual_punctured_subspaces_disjoint : Prop :=
  ∀ {R : Type} (F : PositiveDefiniteField R) {a b : Nat} (u v : Fin (a + b) → R),
    innerProd F.toExactScalarRing u u = F.one →
    (∀ k : Fin (a + b), ¬ (k.val < a) → u k = F.zero) →
    (∀ k : Fin (a + b), k.val < a → v k = F.zero) →
    ¬ SameRay F.toExactScalarRing u v
abbrev Stmt_group_covariant_mcisqls : Prop :=
  ∀ {R : Type} (S : ExactScalarRing R), S.one ≠ S.zero →
    ∀ {n : Nat} (G : FinAbelianGroup n) (M : Fin n → Fin n → R) (eps : Fin n → R),
    (∀ d, d ≠ G.zero → M d G.zero = S.zero) →
    (∀ d, d ≠ G.zero → M d d = S.zero) →
    (∀ d1 d2, d1 ≠ G.zero → d2 ≠ G.zero → innerProd S (M d1) (M d2) = kronecker S d1 d2) →
    (∀ d, S.mul (S.conj (eps d)) (eps d) = S.one) →
    (∀ d, eps d ≠ S.zero) →
    (∀ d r, d ≠ G.zero → M (G.neg d) (G.sub r d) = S.mul (eps d) (M d r)) →
    IsISQLS S (groupCovariantQLS S G M)
abbrev Stmt_mcisqls_direct_product : Prop :=
  ∀ {R : Type} (F : PositiveDefiniteField R) {n m : Nat} (hm : m > 0)
    (A : Fin n → Fin n → Fin n → R)
    (B : Fin m → Fin m → Fin m → R)
    (C : Fin m → Fin m → Fin m → R),
    IsISQLS F.toExactScalarRing A → IsISQLS F.toExactScalarRing B → IsQLS F.toExactScalarRing C →
    IsISQLS F.toExactScalarRing (directProductISQLS F.toExactScalarRing hm A B C)
abbrev Stmt_mcisqls_direct_product_maximal : Prop :=
  ∀ {R : Type} (F : ExactField R) {n m : Nat} (hm : m > 0)
    (A : Fin n → Fin n → Fin n → R)
    (B : Fin m → Fin m → Fin m → R)
    (C : Fin m → Fin m → Fin m → R),
    IsMCISQLS F.toExactScalarRing A → IsMCISQLS F.toExactScalarRing B → IsMCQLS F.toExactScalarRing C →
    IsMCISQLS F.toExactScalarRing (directProductISQLS F.toExactScalarRing hm A B C)
abbrev Stmt_real_vecs_complex_sameRay_pm1 : Prop :=
  ∀ {R : Type} (F : ExactField R) {n : Nat} (u v : Fin n → R),
    (∀ k, F.conj (u k) = u k) →
    (∀ k, F.conj (v k) = v k) →
    innerProd F.toExactScalarRing u u = innerProd F.toExactScalarRing v v →
    innerProd F.toExactScalarRing v v ≠ F.zero →
    SameRay F.toExactScalarRing u v →
    (∀ k, u k = v k) ∨ (∀ k, u k = F.neg (v k))
abbrev Stmt_mcisqls7_rational_family : Prop :=
  ∀ p q : Int,
    let D := p * p + 7 * q * q
    let a := 2 * q * (p - q)
    let b := 2 * q * (p + 3 * q)
    let c := p * p - q * q
    3 * a * a + b * b + c * c = D * D ∧ b * c - a * (b + c) - a * a = 0
abbrev Stmt_mcisqls11_rational_family : Prop :=
  ∀ p q : Int,
    let D := p * p + 11 * q * q
    let c := 2 * q * (p + q)
    let a := 2 * q * (5 * q - p)
    let b := p * p - q * q
    5 * c * c + a * a + b * b = D * D ∧ a * b + c * (a + b) - 2 * c * c = 0
abbrev Stmt_bjorck_p23_card_528 : Prop :=
  isPerm 23 perm_p23_528 = true ∧
  reps_p23_528.length = 528 ∧
  reps_p23_528.all (fun c => c.1 < 23 && c.2 < 23) = true ∧
  reps_p23_528.Pairwise (fun c1 c2 => bjorckSig 23 perm_p23_528 c1.1 c1.2 ≠ bjorckSig 23 perm_p23_528 c2.1 c2.2)
abbrev Stmt_bjorck_p11_p19_p31_cyclic_venn : Prop :=
  (isPerm 11 perm_p11_120 = true ∧ reps_p11_120.length = 120 ∧
   reps_p11_120.all (fun c => c.1 < 11 && c.2 < 11) = true ∧
   reps_p11_120.Pairwise (fun c1 c2 => bjorckSig 11 perm_p11_120 c1.1 c1.2 ≠ bjorckSig 11 perm_p11_120 c2.1 c2.2)) ∧
  (isPerm 19 perm_p19_360 = true ∧ reps_p19_360.length = 360 ∧
   reps_p19_360.all (fun c => c.1 < 19 && c.2 < 19) = true ∧
   reps_p19_360.Pairwise (fun c1 c2 => bjorckSig 19 perm_p19_360 c1.1 c1.2 ≠ bjorckSig 19 perm_p19_360 c2.1 c2.2)) ∧
  (isPerm 31 perm_p31_960 = true ∧ reps_p31_960.length = 960 ∧
   reps_p31_960.all (fun c => c.1 < 31 && c.2 < 31) = true ∧
   reps_p31_960.Pairwise (fun c1 c2 => bjorckSig 31 perm_p31_960 c1.1 c1.2 ≠ bjorckSig 31 perm_p31_960 c2.1 c2.2))
abbrev Stmt_bjorck_p7_card_41 : Prop :=
  isPerm 7 perm_p7_41 = true ∧
  reps_p7_41.length = 41 ∧
  reps_p7_41.all (fun c => c.1 < 7 && c.2 < 7) = true ∧
  reps_p7_41.Pairwise (fun c1 c2 => bjorckSig 7 perm_p7_41 c1.1 c1.2 ≠ bjorckSig 7 perm_p7_41 c2.1 c2.2)
abbrev Stmt_petrescu_p7_card_45 : Prop :=
  checkPetrescuHadamard = true ∧
  isPerm 7 petrescuPerm = true ∧
  reps_petrescu_45.length = 45 ∧
  reps_petrescu_45.all (fun c => c.1 < 7 && c.2 < 7) = true ∧
  reps_petrescu_45.Pairwise (fun c1 c2 => petrescuRaySig c1.1 c1.2 ≠ petrescuRaySig c2.1 c2.2)
abbrev Stmt_golden_poa5_card_20 : Prop :=
  checkPoa5Ortho = true ∧ checkPoa5Distinct20 = true
abbrev Stmt_sparse_qls5_card_25 : Prop :=
  checkQls5_25Ortho = true ∧ checkQls5_25Distinct25 = true
abbrev Stmt_mcisqls_7_half_int : Prop :=
  checkZnIntMCISQLS 7 2 mat_mc7_half = true ∧
  upperTriCheck 7 cells_mc7_half = true ∧
  cells_mc7_half.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 7 2 mat_mc7_half c1.1 c1.2) ≠ canonSignInt (znCellVecInt 7 2 mat_mc7_half c2.1 c2.2))
abbrev Stmt_mcisqls_7_quarter_int : Prop :=
  checkZnIntMCISQLS 7 4 mat_mc7_quarter = true ∧
  upperTriCheck 7 cells_mc7_quarter = true ∧
  cells_mc7_quarter.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 7 4 mat_mc7_quarter c1.1 c1.2) ≠ canonSignInt (znCellVecInt 7 4 mat_mc7_quarter c2.1 c2.2))
abbrev Stmt_mcisqls_8_zsqrt2 : Prop :=
  checkZSqrtMCISQLS 2 8 2 (-1) (znSub 8) (fun a _ => znNeg 8 a) mat_mc8_zsqrt2 = true ∧
  upperTriCheck 8 cells_mc8_zsqrt2 = true ∧
  cells_mc8_zsqrt2.Pairwise (fun c1 c2 => zsqrtCanonFlat (groupCellVecZSqrt 2 8 2 (znSub 8) mat_mc8_zsqrt2 c1.1 c1.2) ≠ zsqrtCanonFlat (groupCellVecZSqrt 2 8 2 (znSub 8) mat_mc8_zsqrt2 c2.1 c2.2))
abbrev Stmt_mcisqls_9_f32_golden : Prop :=
  checkZSqrtMCISQLS 5 9 6 1 f32Sub (fun a _ => f32Neg a) mat_mc9_golden = true ∧
  upperTriCheck 9 cells_mc9_golden = true ∧
  cells_mc9_golden.Pairwise (fun c1 c2 => zsqrtCanonFlat (groupCellVecZSqrt 5 9 6 f32Sub mat_mc9_golden c1.1 c1.2) ≠ zsqrtCanonFlat (groupCellVecZSqrt 5 9 6 f32Sub mat_mc9_golden c2.1 c2.2))
abbrev Stmt_mcisqls_11_third_int : Prop :=
  checkZnIntMCISQLS 11 3 mat_mc11_third = true ∧
  upperTriCheck 11 cells_mc11_third = true ∧
  cells_mc11_third.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 11 3 mat_mc11_third c1.1 c1.2) ≠ canonSignInt (znCellVecInt 11 3 mat_mc11_third c2.1 c2.2))
abbrev Stmt_mcisqls_11_fifth_int : Prop :=
  checkZnIntMCISQLS 11 5 mat_mc11_fifth = true ∧
  upperTriCheck 11 cells_mc11_fifth = true ∧
  cells_mc11_fifth.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 11 5 mat_mc11_fifth c1.1 c1.2) ≠ canonSignInt (znCellVecInt 11 5 mat_mc11_fifth c2.1 c2.2))
abbrev Stmt_mcisqls_13_cubic : Prop :=
  checkZCubic13MCISQLS 13 52 mat_mc13_cubic = true ∧
  upperTriCheck 13 cells_mc13_cubic = true ∧
  cells_mc13_cubic.Pairwise (fun c1 c2 =>
    zcubic13CanonFlat (znCellVecZCubic13 13 52 mat_mc13_cubic c1.1 c1.2) ≠
    zcubic13CanonFlat (znCellVecZCubic13 13 52 mat_mc13_cubic c2.1 c2.2))
abbrev Stmt_mcisqls_16_biquad : Prop :=
  checkZBiQuad2_113MCISQLS 16 101700 (-1) mat_mc16_biquad = true ∧
  upperTriCheck 16 cells_mc16_biquad = true ∧
  cells_mc16_biquad.Pairwise (fun c1 c2 =>
    zbiquad2_113CanonFlat (znCellVecZBiQuad2_113 16 ⟨0, 0, 30, 0⟩ mat_mc16_biquad c1.1 c1.2) ≠
    zbiquad2_113CanonFlat (znCellVecZBiQuad2_113 16 ⟨0, 0, 30, 0⟩ mat_mc16_biquad c2.1 c2.2))
abbrev Stmt_mcisqls_17_int : Prop :=
  checkZnIntMCISQLS 17 17 mat_mc17 = true ∧
  upperTriCheck 17 cells_mc17 = true ∧
  cells_mc17.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 17 17 mat_mc17 c1.1 c1.2) ≠ canonSignInt (znCellVecInt 17 17 mat_mc17 c2.1 c2.2))
abbrev Stmt_mcisqls_19_int : Prop :=
  checkZnIntMCISQLS 19 19 mat_mc19 = true ∧
  upperTriCheck 19 cells_mc19 = true ∧
  cells_mc19.Pairwise (fun c1 c2 => canonSignInt (znCellVecInt 19 19 mat_mc19 c1.1 c1.2) ≠ canonSignInt (znCellVecInt 19 19 mat_mc19 c2.1 c2.2))
abbrev Stmt_mcisqls_23_zsqrt2 : Prop :=
  checkZSqrtMCISQLS 2 23 23 1 (znSub 23) (fun a _ => znNeg 23 a) mat_mc23_zsqrt2 = true ∧
  upperTriCheck 23 cells_mc23_zsqrt2 = true ∧
  cells_mc23_zsqrt2.Pairwise (fun c1 c2 =>
    zsqrtCanonFlat (groupCellVecZSqrt 2 23 23 (znSub 23) mat_mc23_zsqrt2 c1.1 c1.2) ≠
    zsqrtCanonFlat (groupCellVecZSqrt 2 23 23 (znSub 23) mat_mc23_zsqrt2 c2.1 c2.2))
abbrev Stmt_adversarial_boundary_checks : Prop :=
  ((bjorckCD 0 3).1 = 0 ∧ (bjorckCD 0 3).2 = 1) ∧
  checkZnIntMCISQLS 7 2 tampered_mc7_half = false ∧
  checkZSqrtMCISQLS 2 8 2 1 (znSub 8) (fun a _ => znNeg 8 a) mat_mc8_zsqrt2 = false ∧
  ZSqrt.dot [⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] [⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩] ≠ (ZSqrt.zero : ZSqrt 5) ∧
  Zeta6.hermDot (petrescuCol 0) ((petrescuCol 1).set 1 (Zeta6.powMod6 2)) ≠ Zeta6.zero ∧
  (bjorckSig 23 (List.range 23) 0 0 = bjorckSig 23 (List.range 23) 1 1 ∧
   bjorckSig 23 (List.range 23) 0 0 = bjorckSig 23 (List.range 23) 22 22) ∧
  checkZBiQuad2_113MCISQLS 16 101700 (-1) tampered_mc16_biquad = false ∧
  checkZCubic13MCISQLS 13 52 tampered_mc13_cubic = false
end
end Challenge
namespace Palomar
open Challenge
public theorem thm_isqls4_impossible : Stmt_isqls4_impossible := by sorry
public theorem thm_z5_covariant_isqls5_classical : Stmt_z5_covariant_isqls5_classical := by sorry
public theorem thm_bjorck_non_cyclotomic : Stmt_bjorck_non_cyclotomic := by sorry
public theorem thm_bjorck_alpha_pow_ne_one : Stmt_bjorck_alpha_pow_ne_one := by sorry
public theorem thm_hadamard_schur_isQLS : Stmt_hadamard_schur_isQLS := by sorry
public theorem thm_dual_punctured_odd_order : Stmt_dual_punctured_odd_order := by sorry
public theorem thm_dual_punctured_subspaces_disjoint : Stmt_dual_punctured_subspaces_disjoint := by sorry
public theorem thm_group_covariant_mcisqls : Stmt_group_covariant_mcisqls := by sorry
public theorem thm_mcisqls_direct_product : Stmt_mcisqls_direct_product := by sorry
public theorem thm_mcisqls_direct_product_maximal : Stmt_mcisqls_direct_product_maximal := by sorry
public theorem thm_real_vecs_complex_sameRay_pm1 : Stmt_real_vecs_complex_sameRay_pm1 := by sorry
public theorem thm_mcisqls7_rational_family : Stmt_mcisqls7_rational_family := by sorry
public theorem thm_mcisqls11_rational_family : Stmt_mcisqls11_rational_family := by sorry
public theorem thm_bjorck_p23_card_528 : Stmt_bjorck_p23_card_528 := by sorry
public theorem thm_bjorck_p11_p19_p31_cyclic_venn : Stmt_bjorck_p11_p19_p31_cyclic_venn := by sorry
public theorem thm_bjorck_p7_card_41 : Stmt_bjorck_p7_card_41 := by sorry
public theorem thm_petrescu_p7_card_45 : Stmt_petrescu_p7_card_45 := by sorry
public theorem thm_golden_poa5_card_20 : Stmt_golden_poa5_card_20 := by sorry
public theorem thm_sparse_qls5_card_25 : Stmt_sparse_qls5_card_25 := by sorry
public theorem thm_mcisqls_7_half_int : Stmt_mcisqls_7_half_int := by sorry
public theorem thm_mcisqls_7_quarter_int : Stmt_mcisqls_7_quarter_int := by sorry
public theorem thm_mcisqls_8_zsqrt2 : Stmt_mcisqls_8_zsqrt2 := by sorry
public theorem thm_mcisqls_9_f32_golden : Stmt_mcisqls_9_f32_golden := by sorry
public theorem thm_mcisqls_11_third_int : Stmt_mcisqls_11_third_int := by sorry
public theorem thm_mcisqls_11_fifth_int : Stmt_mcisqls_11_fifth_int := by sorry
public theorem thm_mcisqls_13_cubic : Stmt_mcisqls_13_cubic := by sorry
public theorem thm_mcisqls_16_biquad : Stmt_mcisqls_16_biquad := by sorry
public theorem thm_mcisqls_17_int : Stmt_mcisqls_17_int := by sorry
public theorem thm_mcisqls_19_int : Stmt_mcisqls_19_int := by sorry
public theorem thm_mcisqls_23_zsqrt2 : Stmt_mcisqls_23_zsqrt2 := by sorry
public theorem thm_adversarial_boundary_checks : Stmt_adversarial_boundary_checks := by sorry
end Palomar
