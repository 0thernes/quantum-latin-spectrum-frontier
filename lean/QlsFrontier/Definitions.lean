module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.Rings

/-!
# Literal Definitions of Quantum Latin Squares, POAs, and MCISQLS (`QlsFrontier.Definitions`)

Every mathematical definition in this file matches the literal textbook and paper
definitions (Musto & Vicary 2016; Zhang, Lv & Cao 2026 `arXiv:2607.19969v2`;
Zhang & Cao 2026 `arXiv:2609.24653v1`) with zero surrogate encodings:
- Exact Hermitian inner product `innerProd S u v = ∑ k, conj(u k) * v k`.
- Exact projective ray equivalence `SameRay S u v : ∃ c, c ≠ 0 ∧ ∀ k, u k = c * v k`
  (and for scaled integer/quadratic-ring witnesses, exact vanishing of all 2×2 minors
  with non-zero norms).
- Literal `IsQLS`, `IsSymmetricQLS`, `IsIdempotentQLS`, `IsISQLS`, `IsMCISQLS`, `IsPOA`.
-/

namespace QlsFrontier
@[expose] public section

/-- Exact sum over `Fin n` in an `ExactScalarRing`. -/
public def finSum {R : Type} (S : ExactScalarRing R) {n : Nat} (f : Fin n → R) : R :=
  Fin.foldl n (fun acc i => S.add acc (f i)) S.zero

/-- Literal Hermitian inner product $\langle u, v \rangle = \sum_{k=0}^{n-1} \overline{u_k} v_k$. -/
public def innerProd {R : Type} (S : ExactScalarRing R) {n : Nat} (u v : Fin n → R) : R :=
  finSum S (fun k => S.mul (S.conj (u k)) (v k))

/-- Standard basis vector $|i\rangle \in R^n$. -/
public def stdBasis {R : Type} (S : ExactScalarRing R) {n : Nat} (i : Fin n) : Fin n → R :=
  fun k => if k = i then S.one else S.zero

/-- Kronecker delta $\delta_{a,b}$ in `R`. -/
public def kronecker {R : Type} (S : ExactScalarRing R) {α : Type} [DecidableEq α] (a b : α) : R :=
  if a = b then S.one else S.zero

/-- Literal projective equivalence of two vectors: `u` and `v` lie on the same complex/real ray
    iff there exists a nonzero scalar `c` with `u = c • v`. -/
public def SameRay {R : Type} (S : ExactScalarRing R) {n : Nat} (u v : Fin n → R) : Prop :=
  ∃ c : R, c ≠ S.zero ∧ ∀ k : Fin n, u k = S.mul c (v k)

/-- A family of `n` vectors in $R^n$ forms an orthonormal basis. -/
public def IsOrthonormalBasis {R : Type} (S : ExactScalarRing R) {n : Nat}
    (B : Fin n → Fin n → R) : Prop :=
  ∀ i j : Fin n, innerProd S (B i) (B j) = kronecker S i j

/-- Literal Quantum Latin Square of order `n`: an `n × n` grid of vectors in $R^n$ such that
    every row and every column forms an orthonormal basis. -/
public def IsQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  (∀ i : Fin n, IsOrthonormalBasis S (fun j => Q i j)) ∧
  (∀ j : Fin n, IsOrthonormalBasis S (fun i => Q i j))

/-- A QLS is symmetric if `Q i j` and `Q j i` represent the same projective ray
    (in particular, `Q i j = ± Q j i` or `c * Q j i` for a unit scalar `c`). -/
public def IsSymmetricQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  ∀ i j : Fin n, SameRay S (Q i j) (Q j i)

/-- A QLS is idempotent if its main diagonal is projectively the computational basis:
    `Q i i ~ |i⟩` for all `i`. -/
public def IsIdempotentQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  ∀ i : Fin n, SameRay S (Q i i) (stdBasis S i)

/-- Literal Idempotent Symmetric Quantum Latin Square (`ISQLS(n)`). -/
public def IsISQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  IsQLS S Q ∧ IsSymmetricQLS S Q ∧ IsIdempotentQLS S Q

/-- Literal Maximum Cardinality Quantum Latin Square (`MCQLS(n)`):
    a `QLS(n)` whose `n^2` cells are pairwise projectively distinct. -/
public def IsMCQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  IsQLS S Q ∧
  ∀ i₁ j₁ i₂ j₂ : Fin n, SameRay S (Q i₁ j₁) (Q i₂ j₂) → (i₁ = i₂ ∧ j₁ = j₂)

/-- Literal Complex Hadamard matrix of order `n` (scaled by `invSqrtN`, where
    `conj(invSqrtN) * invSqrtN = 1/n`): all entries have unit modulus and distinct
    columns are Hermitian orthogonal. -/
public def IsComplexHadamard {R : Type} (S : ExactScalarRing R) {n : Nat}
    (invSqrtN : R) (H : Fin n → Fin n → R) : Prop :=
  (∀ r c : Fin n, S.mul (S.conj (H r c)) (H r c) = S.one) ∧
  (∀ c₁ c₂ : Fin n,
    S.mul (S.mul (S.conj invSqrtN) invSqrtN)
      (innerProd S (fun r => H r c₁) (fun r => H r c₂)) = kronecker S c₁ c₂)

/-- Musto–Vicary Schur-product array $\Phi(H_1, P_\pi \overline{H_2})$:
    entry `(i, j)` has coordinate `r` equal to `invSqrtN * H1 r i * conj(H2 (perm r) j)`. -/
public def schurQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (invSqrtN : R) (H1 H2 : Fin n → Fin n → R) (perm : Fin n → Fin n) :
    Fin n → Fin n → Fin n → R :=
  fun i j r => S.mul invSqrtN (S.mul (H1 r i) (S.conj (H2 (perm r) j)))

/-- Literal Maximum Cardinality Idempotent Symmetric QLS (`MCISQLS(n)`):
    an `ISQLS(n)` whose `n(n+1)/2` upper-triangular cells `(i ≤ j)` are pairwise
    projectively distinct. -/
public def IsMCISQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (Q : Fin n → Fin n → Fin n → R) : Prop :=
  IsISQLS S Q ∧
  ∀ i₁ j₁ i₂ j₂ : Fin n, i₁.val ≤ j₁.val → i₂.val ≤ j₂.val →
    SameRay S (Q i₁ j₁) (Q i₂ j₂) → (i₁ = i₂ ∧ j₁ = j₂)

/-- Literal Punctured Orthonormal Array `POA(m)` in $R^{m-1}$: an `m × m` grid punctured along
    the main diagonal (`i ≠ j`) whose punctured rows and punctured columns each form an
    orthonormal basis of $R^{m-1}$. -/
public def IsPOA {R : Type} (S : ExactScalarRing R) (m : Nat)
    (P : (i j : Fin m) → i ≠ j → Fin (m - 1) → R) : Prop :=
  (∀ i j₁ j₂ (h₁ : i ≠ j₁) (h₂ : i ≠ j₂),
    innerProd S (P i j₁ h₁) (P i j₂ h₂) = kronecker S j₁ j₂) ∧
  (∀ j i₁ i₂ (h₁ : i₁ ≠ j) (h₂ : i₂ ≠ j),
    innerProd S (P i₁ j h₁) (P i₂ j h₂) = kronecker S i₁ i₂)

/-- Finite abelian group structure on `Fin n` used for Group-Translation Covariant `MCISQLS(n)`. -/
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

public theorem add_zero {n : Nat} (G : FinAbelianGroup n) (a : Fin n) :
    G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

public theorem add_left_cancel {n : Nat} (G : FinAbelianGroup n) {a b c : Fin n}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg, G.zero_add, G.zero_add] at h1
  exact h1

public theorem neg_neg {n : Nat} (G : FinAbelianGroup n) (a : Fin n) :
    G.neg (G.neg a) = a := by
  apply G.add_left_cancel (a := G.neg a)
  rw [G.add_neg, G.add_comm, G.add_neg]

public theorem neg_add {n : Nat} (G : FinAbelianGroup n) (a b : Fin n) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.add_left_cancel (a := G.add a b)
  rw [G.add_neg]
  rw [G.add_assoc, ← G.add_assoc b (G.neg a) (G.neg b), G.add_comm b (G.neg a)]
  rw [G.add_assoc (G.neg a) b (G.neg b), G.add_neg, G.add_zero, G.add_neg]

public theorem neg_zero {n : Nat} (G : FinAbelianGroup n) : G.neg G.zero = G.zero := by
  apply G.add_left_cancel (a := G.zero)
  rw [G.add_neg, G.zero_add]

public theorem sub_self {n : Nat} (G : FinAbelianGroup n) (a : Fin n) :
    G.sub a a = G.zero := G.add_neg a

public theorem sub_eq_zero_iff {n : Nat} (G : FinAbelianGroup n) (a b : Fin n) :
    G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => G.add x b) h
    simp only [sub] at h1
    rw [G.add_assoc, G.add_comm (G.neg b) b, G.add_neg, G.add_zero, G.zero_add] at h1
    exact h1
  · intro h; subst h; exact G.sub_self a

public theorem sub_sub_cancel {n : Nat} (G : FinAbelianGroup n) (k i j : Fin n) :
    G.sub (G.sub k i) (G.sub j i) = G.sub k j := by
  simp only [sub]
  rw [G.neg_add, G.neg_neg]
  rw [G.add_assoc k (G.neg i) (G.add (G.neg j) i)]
  rw [G.add_comm (G.neg j) i, ← G.add_assoc (G.neg i) i (G.neg j)]
  rw [G.add_comm (G.neg i) i, G.add_neg, G.zero_add]

public theorem neg_sub {n : Nat} (G : FinAbelianGroup n) (a b : Fin n) :
    G.neg (G.sub a b) = G.sub b a := by
  simp only [sub]
  rw [G.neg_add, G.neg_neg, G.add_comm]

end FinAbelianGroup

/-! ### Helper Lemmas for `finSum` -/

public theorem finSum_congr {R : Type} (S : ExactScalarRing R) {n : Nat}
    {f g : Fin n → R} (h : ∀ i, f i = g i) : finSum S f = finSum S g := by
  unfold finSum
  have hf : f = g := funext h
  rw [hf]

public theorem finSum_zero {R : Type} (S : ExactScalarRing R) {n : Nat} :
    finSum S (fun (_ : Fin n) => S.zero) = S.zero := by
  unfold finSum
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    rw [ih, S.add_zero]

public theorem finSum_add {R : Type} (S : ExactScalarRing R) {n : Nat}
    (f g : Fin n → R) :
    finSum S (fun i => S.add (f i) (g i)) = S.add (finSum S f) (finSum S g) := by
  unfold finSum
  induction n with
  | zero => simp [S.zero_add]
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    dsimp only
    rw [S.add_assoc _ _ (S.add (f (Fin.last k)) (g (Fin.last k))),
        ← S.add_assoc (Fin.foldl k (fun acc i => S.add acc (g i.castSucc)) S.zero) (f (Fin.last k)) (g (Fin.last k)),
        S.add_comm (Fin.foldl k (fun acc i => S.add acc (g i.castSucc)) S.zero) (f (Fin.last k)),
        S.add_assoc (f (Fin.last k)) _ (g (Fin.last k)),
        ← S.add_assoc]

public theorem finSum_mul_left {R : Type} (S : ExactScalarRing R) {n : Nat}
    (c : R) (f : Fin n → R) :
    finSum S (fun i => S.mul c (f i)) = S.mul c (finSum S f) := by
  unfold finSum
  induction n with
  | zero => simp [S.mul_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    rw [ih (fun i => f i.castSucc), ← S.left_distrib]

public theorem finSum_mul_right {R : Type} (S : ExactScalarRing R) {n : Nat}
    (f : Fin n → R) (c : R) :
    finSum S (fun i => S.mul (f i) c) = S.mul (finSum S f) c := by
  unfold finSum
  induction n with
  | zero => simp [S.zero_mul]
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    rw [ih (fun i => f i.castSucc), ← S.right_distrib]

public theorem finSum_single {R : Type} (S : ExactScalarRing R) {n : Nat}
    (j : Fin n) (f : Fin n → R) (hzero : ∀ i, i ≠ j → f i = S.zero) :
    finSum S f = f j := by
  unfold finSum
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    by_cases hlast : j = Fin.last k
    · subst hlast
      have hpre : Fin.foldl k (fun acc (i : Fin k) => S.add acc (f i.castSucc)) S.zero = S.zero := by
        have hcongr : (fun (i : Fin k) => f i.castSucc) = (fun _ => S.zero) := by
          funext i
          exact hzero i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))
        change finSum S (fun (i : Fin k) => f i.castSucc) = S.zero
        rw [hcongr]
        exact finSum_zero S
      rw [hpre, S.zero_add]
    · have hjlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hlast (Fin.ext h))
      let j' : Fin k := ⟨j.val, hjlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have hflast : f (Fin.last k) = S.zero := hzero (Fin.last k) (Ne.symm hlast)
      have hpre : Fin.foldl k (fun acc (i : Fin k) => S.add acc (f i.castSucc)) S.zero = f j'.castSucc :=
        ih j' (fun i => f i.castSucc) (fun i hi => hzero i.castSucc (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq
          simpa [j'] using this))))
      rw [hpre, hcast, hflast, S.add_zero]

/-- Swap order of summation in a finite double sum over `Fin m × Fin n`. -/
public theorem finSum_swap {R : Type} (S : ExactScalarRing R) {m n : Nat}
    (F : Fin m → Fin n → R) :
    finSum S (fun i => finSum S (fun j => F i j)) =
    finSum S (fun j => finSum S (fun i => F i j)) := by
  induction m with
  | zero =>
    have h0 : finSum S (fun (j : Fin n) => finSum S (fun (i : Fin 0) => F i j)) = S.zero := by
      have hc : (fun (j : Fin n) => finSum S (fun (i : Fin 0) => F i j)) = (fun _ => S.zero) := by
        funext j; rfl
      rw [hc]
      exact finSum_zero S
    exact h0.symm
  | succ k ih =>
    have hL : finSum S (fun (i : Fin (k + 1)) => finSum S (fun j => F i j)) =
        S.add (finSum S (fun (i : Fin k) => finSum S (fun j => F i.castSucc j)))
              (finSum S (fun j => F (Fin.last k) j)) := by
      unfold finSum
      rw [Fin.foldl_succ_last]
    have hR : finSum S (fun j => finSum S (fun (i : Fin (k + 1)) => F i j)) =
        S.add (finSum S (fun j => finSum S (fun (i : Fin k) => F i.castSucc j)))
              (finSum S (fun j => F (Fin.last k) j)) := by
      rw [← finSum_add S]
      apply finSum_congr
      intro j
      unfold finSum
      rw [Fin.foldl_succ_last]
    rw [hL, hR, ih (fun i j => F i.castSucc j)]

/-- Re-indexing `finSum` by any bijection `e : Fin n → Fin n` (with inverse `eInv`). -/
public theorem finSum_bijection {R : Type} (S : ExactScalarRing R) {n : Nat}
    (e eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i)
    (hr : ∀ j, e (eInv j) = j)
    (f : Fin n → R) :
    finSum S (fun i => f (e i)) = finSum S f := by
  have h1 : finSum S (fun i => finSum S (fun j => if e i = j then f j else S.zero)) =
      finSum S (fun i => f (e i)) := by
    apply finSum_congr
    intro i
    have hs := finSum_single S (e i) (fun j => if e i = j then f j else S.zero)
      (fun j hj => by simp [Ne.symm hj])
    simpa using hs
  have h2 : finSum S (fun j => finSum S (fun i => if e i = j then f j else S.zero)) =
      finSum S f := by
    apply finSum_congr
    intro j
    have hs := finSum_single S (eInv j) (fun i => if e i = j then f j else S.zero)
      (fun i hi => by
        have hne : e i ≠ j := by
          intro heq
          apply hi
          rw [← hl i, heq]
        simp [hne])
    simpa [hr j] using hs
  rw [← h1, finSum_swap S, h2]

end
end QlsFrontier
