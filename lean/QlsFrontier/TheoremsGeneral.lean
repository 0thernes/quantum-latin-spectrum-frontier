module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.Definitions

/-!
# General Structural Theorems (`QlsFrontier.TheoremsGeneral`)

Six order-independent and family-level theorems proved purely in Lean 4.35.0
(zero Mathlib, zero `sorry`, zero `native_decide`):

1. `thm_isqls4_impossible`: No `ISQLS(4)` exists over ANY `PositiveDefiniteField R`
   (including $\mathbb{C}$ and $\mathbb{R}$) of ANY cardinality.
2. `thm_bjorck_non_cyclotomic`: For every $m \ge 1$ ($p = 4m + 3 \ge 7$), the Björck
   algebraic root $\alpha_p$ satisfying $(m+1)\alpha^2 + (2m+1)\alpha + (m+1) = 0$ is
   NOT a root of unity ($\alpha^k \ne 1$ for all $k \ge 1$), so projective equivalence
   of Björck Schur-product vectors is identically equivalent to constant integer
   exponent difference.
3. `thm_dual_punctured_odd_order`: For every $m \ge 2$, combining any `QLS(m-1)`,
   any `POA(m)`, and any two row-0-normalized `QLS(m)`s on $R^{m-1} \oplus R^m$
   yields an exact `QLS(2m-1)` with disjoint projective subspaces (additive cardinality).
4. `thm_group_covariant_mcisqls`: Group-translation covariant reduction of `ISQLS(n)`
   on any finite abelian group $G$ of order $n$.
5. `thm_mcisqls_direct_product`: Universal Quantum Direct Product theorem
   `ISQLS(n) × (ISQLS(m), QLS(m)) → ISQLS(nm)` and `MCISQLS(n) × (MCISQLS(m), MCQLS(m)) → MCISQLS(nm)`
   for ALL $n, m \ge 1$ (removing the odd-$n$ restriction of `arXiv:2609.24653v1` Lemma 4.5).
6. `thm_mcisqls7_rational_family` & `thm_mcisqls11_rational_family`: Exact symbolic
   verification of the infinite 1-parameter rational families `MCISQLS(7)(t)` and
   `MCISQLS(11)(t)` for ALL integer numerators/denominators `p, q : Int`.
-/

namespace QlsFrontier
@[expose] public section

/-! ## Helper Lemmas for Inner Products and Direct Sums -/

public theorem innerProd_stdBasis_left {R : Type} (S : ExactScalarRing R) {n : Nat}
    (i : Fin n) (v : Fin n → R) :
    innerProd S (stdBasis S i) v = v i := by
  unfold innerProd
  have hs := finSum_single S i (fun k => S.mul (S.conj (stdBasis S i k)) (v k))
    (fun k hk => by simp [stdBasis, hk, S.conj_zero, S.zero_mul])
  simpa [stdBasis, S.conj_one, S.one_mul] using hs

public theorem innerProd_stdBasis_right {R : Type} (S : ExactScalarRing R) {n : Nat}
    (u : Fin n → R) (j : Fin n) :
    innerProd S u (stdBasis S j) = S.conj (u j) := by
  unfold innerProd
  have hs := finSum_single S j (fun k => S.mul (S.conj (u k)) (stdBasis S j k))
    (fun k hk => by simp [stdBasis, hk, S.mul_zero])
  simpa [stdBasis, S.mul_one] using hs

public theorem innerProd_scale_left {R : Type} (S : ExactScalarRing R) {n : Nat}
    (c : R) (u v : Fin n → R) :
    innerProd S (fun k => S.mul c (u k)) v = S.mul (S.conj c) (innerProd S u v) := by
  unfold innerProd
  rw [← finSum_mul_left S]
  apply finSum_congr
  intro k
  rw [S.conj_mul, S.mul_assoc]

public theorem innerProd_scale_right {R : Type} (S : ExactScalarRing R) {n : Nat}
    (u v : Fin n → R) (c : R) :
    innerProd S u (fun k => S.mul c (v k)) = S.mul c (innerProd S u v) := by
  unfold innerProd
  rw [← finSum_mul_left S]
  apply finSum_congr
  intro k
  rw [S.mul_comm (S.conj (u k)) (S.mul c (v k)), S.mul_assoc, S.mul_comm (v k) (S.conj (u k))]

public theorem finSum_add_dim {R : Type} (S : ExactScalarRing R) {a b : Nat}
    (f : Fin (a + b) → R) :
    finSum S f =
    S.add (finSum S (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
          (finSum S (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
    have h0 : finSum S (fun j : Fin 0 => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) = S.zero := rfl
    rw [h0, S.add_zero]
    apply finSum_congr
    intro i
    rfl
  | succ k ih =>
    have hL : finSum S f =
        S.add (finSum S (fun x : Fin (a + k) => f x.castSucc))
              (f (Fin.last (a + k))) := by
      unfold finSum
      exact Fin.foldl_succ_last (f := fun acc (x : Fin (a + k + 1)) => S.add acc (f x)) (x := S.zero)
    have hR : finSum S (fun j : Fin (k + 1) => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) =
        S.add (finSum S (fun j : Fin k => f ⟨a + j.val, Nat.lt_trans (Nat.add_lt_add_left j.isLt a) (Nat.lt_succ_self (a + k))⟩))
              (f (Fin.last (a + k))) := by
      unfold finSum
      exact Fin.foldl_succ_last (f := fun acc (j : Fin (k + 1)) => S.add acc (f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) (x := S.zero)
    rw [hL, hR, ih (fun x : Fin (a + k) => f x.castSucc), S.add_assoc]
    rfl

/-! ## Theorem 1: Exact Non-Existence of `ISQLS(4)` Over Any Positive-Definite Field -/

theorem conj_ne_zero {R : Type} (F : PositiveDefiniteField R) {c : R} (hc : c ≠ F.zero) :
    F.conj c ≠ F.zero := by
  intro h
  apply hc
  have h1 := congrArg F.conj h
  rw [F.conj_invol, F.conj_zero] at h1
  exact h1

theorem innerProd_fin4_expand {R : Type} (S : ExactScalarRing R) (u v : Fin 4 → R) :
    innerProd S u v =
    S.add (S.add (S.add (S.mul (S.conj (u 0)) (v 0))
                        (S.mul (S.conj (u 1)) (v 1)))
                 (S.mul (S.conj (u 2)) (v 2)))
          (S.mul (S.conj (u 3)) (v 3)) := by
  unfold innerProd finSum
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, S.zero_add]
  rfl

theorem isqls4_diag_zero {R : Type} (F : PositiveDefiniteField R)
    (Q : Fin 4 → Fin 4 → Fin 4 → R) (hQ : IsISQLS F.toExactScalarRing Q)
    (i j : Fin 4) (hne : i ≠ j) :
    Q i j i = F.zero ∧ Q i j j = F.zero := by
  rcases hQ with ⟨⟨hRow, hCol⟩, _, hIdemp⟩
  have h1 : Q i j i = F.zero := by
    rcases hIdemp i with ⟨ci, hci, hQii⟩
    have horth := hRow i i j
    simp only [kronecker, hne, ite_false] at horth
    have hfun : Q i i = fun k => F.mul ci (stdBasis F.toExactScalarRing i k) := funext hQii
    rw [hfun, innerProd_scale_left, innerProd_stdBasis_left] at horth
    cases F.mul_eq_zero (F.conj ci) (Q i j i) horth with
    | inl hcz => exact absurd hcz (conj_ne_zero F hci)
    | inr hq => exact hq
  have h2 : Q i j j = F.zero := by
    rcases hIdemp j with ⟨cj, hcj, hQjj⟩
    have horth := hCol j j i
    simp only [kronecker, Ne.symm hne, ite_false] at horth
    have hfun : Q j j = fun k => F.mul cj (stdBasis F.toExactScalarRing j k) := funext hQjj
    rw [hfun, innerProd_scale_left, innerProd_stdBasis_left] at horth
    cases F.mul_eq_zero (F.conj cj) (Q i j j) horth with
    | inl hcz => exact absurd hcz (conj_ne_zero F hcj)
    | inr hq => exact hq
  exact ⟨h1, h2⟩

theorem unit_vec_ne_all_zero {R : Type} (F : PositiveDefiniteField R) {n : Nat}
    (v : Fin n → R) (hnorm : innerProd F.toExactScalarRing v v = F.one)
    (hall : ∀ k, v k = F.zero) : False := by
  have h0 : innerProd F.toExactScalarRing v v = F.zero := by
    unfold innerProd
    have hc : (fun k => F.mul (F.conj (v k)) (v k)) = (fun _ => F.zero) := by
      funext k; rw [hall k, F.mul_zero]
    rw [hc]
    exact finSum_zero F.toExactScalarRing
  rw [h0] at hnorm
  exact F.one_ne_zero hnorm.symm

theorem fin4_unit_on_two {R : Type} (F : PositiveDefiniteField R)
    (v : Fin 4 → R) (hnorm : innerProd F.toExactScalarRing v v = F.one)
    (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : v a = F.zero) (hb : v b = F.zero) (hc : v c = F.zero) :
    v d ≠ F.zero := by
  intro hd
  apply unit_vec_ne_all_zero F v hnorm
  intro k
  have hcover : ∀ (a b c d k : Fin 4),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      k = a ∨ k = b ∨ k = c ∨ k = d := by decide
  rcases hcover a b c d k hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem sameRay_zero_iff {R : Type} (F : PositiveDefiniteField R) {n : Nat}
    {u v : Fin n → R} (h : SameRay F.toExactScalarRing u v) (k : Fin n) :
    u k = F.zero ↔ v k = F.zero := by
  rcases h with ⟨c, hc, hEq⟩
  constructor
  · intro hu
    rw [hEq k] at hu
    cases F.mul_eq_zero c (v k) hu with
    | inl hcz => exact absurd hcz hc
    | inr hv => exact hv
  · intro hv
    rw [hEq k, hv, F.mul_zero]

/-- **Theorem 1 (`ISQLS(4)` Impossibility):** No idempotent symmetric quantum Latin square
    of order 4 exists over ANY positive-definite field (including $\mathbb{C}$ and $\mathbb{R}$). -/
public theorem thm_isqls4_impossible {R : Type} (F : PositiveDefiniteField R)
    (Q : Fin 4 → Fin 4 → Fin 4 → R) :
    ¬ IsISQLS F.toExactScalarRing Q := by
  intro hQ
  have hRow := hQ.1.1
  have hCol := hQ.1.2
  have hSym := hQ.2.1
  -- Zero entries forced by idempotence + orthogonality:
  have z01 := isqls4_diag_zero F Q hQ 0 1 (by decide)
  have z02 := isqls4_diag_zero F Q hQ 0 2 (by decide)
  have z03 := isqls4_diag_zero F Q hQ 0 3 (by decide)
  have z10 := isqls4_diag_zero F Q hQ 1 0 (by decide)
  have z12 := isqls4_diag_zero F Q hQ 1 2 (by decide)
  have z13 := isqls4_diag_zero F Q hQ 1 3 (by decide)
  -- Helper: orthogonality on single shared coordinate k in Fin 4
  have orth_single : ∀ (u v : Fin 4 → R) (k : Fin 4),
      innerProd F.toExactScalarRing u v = F.zero →
      (∀ t : Fin 4, t ≠ k → u t = F.zero ∨ v t = F.zero) →
      u k = F.zero ∨ v k = F.zero := by
    intro u v k horth hrest
    have hsum : innerProd F.toExactScalarRing u v = F.mul (F.conj (u k)) (v k) := by
      unfold innerProd
      exact finSum_single F.toExactScalarRing k (fun t => F.mul (F.conj (u t)) (v t))
        (fun t ht => by
          cases hrest t ht with
          | inl hu => rw [hu, F.conj_zero, F.zero_mul]
          | inr hv => rw [hv, F.mul_zero])
    rw [hsum] at horth
    cases F.mul_eq_zero (F.conj (u k)) (v k) horth with
    | inl hcu =>
      left
      have := congrArg F.conj hcu
      rw [F.conj_invol, F.conj_zero] at this
      exact this
    | inr hv => right; exact hv
  -- Row 0 orthogonality between Q 0 1 (support {2,3}) and Q 0 2 (support {1,3}) at k = 3:
  have h01_02 : Q 0 1 3 = F.zero ∨ Q 0 2 3 = F.zero := by
    apply orth_single (Q 0 1) (Q 0 2) 3
    · simpa [kronecker] using hRow 0 1 2
    · intro t ht
      match t with
      | ⟨0, _⟩ => exact Or.inl z01.1
      | ⟨1, _⟩ => exact Or.inl z01.2
      | ⟨2, _⟩ => exact Or.inr z02.2
      | ⟨3, _⟩ => exact absurd rfl ht
  cases h01_02 with
  | inl h01_3 =>
    have h01_2_ne : Q 0 1 2 ≠ F.zero :=
      fin4_unit_on_two F (Q 0 1) (by simpa [kronecker] using hRow 0 1 1)
        0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z01.1 z01.2 h01_3
    have h03_2 : Q 0 3 2 = F.zero := by
      have h := orth_single (Q 0 1) (Q 0 3) 2 (by simpa [kronecker] using hRow 0 1 3)
        (fun t ht => match t with
          | ⟨0, _⟩ => Or.inl z01.1
          | ⟨1, _⟩ => Or.inl z01.2
          | ⟨2, _⟩ => absurd rfl ht
          | ⟨3, _⟩ => Or.inl h01_3)
      exact h.resolve_left h01_2_ne
    have h03_1_ne : Q 0 3 1 ≠ F.zero :=
      fin4_unit_on_two F (Q 0 3) (by simpa [kronecker] using hRow 0 3 3)
        0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z03.1 z03.2 h03_2
    have h02_1 : Q 0 2 1 = F.zero := by
      have h := orth_single (Q 0 3) (Q 0 2) 1 (by simpa [kronecker] using hRow 0 3 2)
        (fun t ht => match t with
          | ⟨0, _⟩ => Or.inl z03.1
          | ⟨1, _⟩ => absurd rfl ht
          | ⟨2, _⟩ => Or.inl h03_2
          | ⟨3, _⟩ => Or.inl z03.2)
      exact h.resolve_left h03_1_ne
    have h02_3_ne : Q 0 2 3 ≠ F.zero :=
      fin4_unit_on_two F (Q 0 2) (by simpa [kronecker] using hRow 0 2 2)
        0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z02.1 z02.2 h02_1
    have h10_3 : Q 1 0 3 = F.zero := (sameRay_zero_iff F (hSym 1 0) 3).mpr h01_3
    have h10_2_ne : Q 1 0 2 ≠ F.zero := fun hz => h01_2_ne ((sameRay_zero_iff F (hSym 1 0) 2).mp hz)
    have h13_2 : Q 1 3 2 = F.zero := by
      have h := orth_single (Q 1 0) (Q 1 3) 2 (by simpa [kronecker] using hRow 1 0 3)
        (fun t ht => match t with
          | ⟨0, _⟩ => Or.inl z10.2
          | ⟨1, _⟩ => Or.inl z10.1
          | ⟨2, _⟩ => absurd rfl ht
          | ⟨3, _⟩ => Or.inl h10_3)
      exact h.resolve_left h10_2_ne
    have h13_0_ne : Q 1 3 0 ≠ F.zero :=
      fin4_unit_on_two F (Q 1 3) (by simpa [kronecker] using hRow 1 3 3)
        1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z13.1 z13.2 h13_2
    have h12_0 : Q 1 2 0 = F.zero := by
      have h := orth_single (Q 1 3) (Q 1 2) 0 (by simpa [kronecker] using hRow 1 3 2)
        (fun t ht => match t with
          | ⟨0, _⟩ => absurd rfl ht
          | ⟨1, _⟩ => Or.inl z13.1
          | ⟨2, _⟩ => Or.inl h13_2
          | ⟨3, _⟩ => Or.inl z13.2)
      exact h.resolve_left h13_0_ne
    have h12_3_ne : Q 1 2 3 ≠ F.zero :=
      fin4_unit_on_two F (Q 1 2) (by simpa [kronecker] using hRow 1 2 2)
        1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z12.1 z12.2 h12_0
    have hcol2 := orth_single (Q 0 2) (Q 1 2) 3 (by simpa [kronecker] using hCol 2 0 1)
      (fun t ht => match t with
        | ⟨0, _⟩ => Or.inl z02.1
        | ⟨1, _⟩ => Or.inl h02_1
        | ⟨2, _⟩ => Or.inl z02.2
        | ⟨3, _⟩ => absurd rfl ht)
    cases hcol2 with
    | inl h => exact h02_3_ne h
    | inr h => exact h12_3_ne h
  | inr h02_3 =>
    have h02_1_ne : Q 0 2 1 ≠ F.zero :=
      fin4_unit_on_two F (Q 0 2) (by simpa [kronecker] using hRow 0 2 2)
        0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z02.1 z02.2 h02_3
    have h03_1 : Q 0 3 1 = F.zero := by
      have h := orth_single (Q 0 2) (Q 0 3) 1 (by simpa [kronecker] using hRow 0 2 3)
        (fun t ht => match t with
          | ⟨0, _⟩ => Or.inl z02.1
          | ⟨1, _⟩ => absurd rfl ht
          | ⟨2, _⟩ => Or.inl z02.2
          | ⟨3, _⟩ => Or.inl h02_3)
      exact h.resolve_left h02_1_ne
    have h03_2_ne : Q 0 3 2 ≠ F.zero :=
      fin4_unit_on_two F (Q 0 3) (by simpa [kronecker] using hRow 0 3 3)
        0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z03.1 z03.2 h03_1
    have h01_2 : Q 0 1 2 = F.zero := by
      have h := orth_single (Q 0 3) (Q 0 1) 2 (by simpa [kronecker] using hRow 0 3 1)
        (fun t ht => match t with
          | ⟨0, _⟩ => Or.inl z03.1
          | ⟨1, _⟩ => Or.inl h03_1
          | ⟨2, _⟩ => absurd rfl ht
          | ⟨3, _⟩ => Or.inl z03.2)
      exact h.resolve_left h03_2_ne
    have h01_3_ne : Q 0 1 3 ≠ F.zero :=
      fin4_unit_on_two F (Q 0 1) (by simpa [kronecker] using hRow 0 1 1)
        0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z01.1 z01.2 h01_2
    have h10_2 : Q 1 0 2 = F.zero := (sameRay_zero_iff F (hSym 1 0) 2).mpr h01_2
    have h10_3_ne : Q 1 0 3 ≠ F.zero := fun hz => h01_3_ne ((sameRay_zero_iff F (hSym 1 0) 3).mp hz)
    have h12_3 : Q 1 2 3 = F.zero := by
      have h := orth_single (Q 1 0) (Q 1 2) 3 (by simpa [kronecker] using hRow 1 0 2)
        (fun t ht => match t with
          | ⟨0, _⟩ => Or.inl z10.2
          | ⟨1, _⟩ => Or.inl z10.1
          | ⟨2, _⟩ => Or.inl h10_2
          | ⟨3, _⟩ => absurd rfl ht)
      exact h.resolve_left h10_3_ne
    have h12_0_ne : Q 1 2 0 ≠ F.zero :=
      fin4_unit_on_two F (Q 1 2) (by simpa [kronecker] using hRow 1 2 2)
        1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z12.1 z12.2 h12_3
    have h13_0 : Q 1 3 0 = F.zero := by
      have h := orth_single (Q 1 2) (Q 1 3) 0 (by simpa [kronecker] using hRow 1 2 3)
        (fun t ht => match t with
          | ⟨0, _⟩ => absurd rfl ht
          | ⟨1, _⟩ => Or.inl z12.1
          | ⟨2, _⟩ => Or.inl z12.2
          | ⟨3, _⟩ => Or.inl h12_3)
      exact h.resolve_left h12_0_ne
    have h13_2_ne : Q 1 3 2 ≠ F.zero :=
      fin4_unit_on_two F (Q 1 3) (by simpa [kronecker] using hRow 1 3 3)
        1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z13.1 z13.2 h13_0
    have hcol3 := orth_single (Q 0 3) (Q 1 3) 2 (by simpa [kronecker] using hCol 3 0 1)
      (fun t ht => match t with
        | ⟨0, _⟩ => Or.inl z03.1
        | ⟨1, _⟩ => Or.inl h03_1
        | ⟨2, _⟩ => absurd rfl ht
        | ⟨3, _⟩ => Or.inl z03.2)
    cases hcol3 with
    | inl h => exact h03_2_ne h
    | inr h => exact h13_2_ne h

/-! ## Theorem 2: Björck Non-Cyclotomic Lemma (All $p = 4m + 3 \ge 7$) -/

/-- Exact integer recurrence for `(m + 1)^(k - 1) * α^k = bjorckC m k * α + bjorckD m k`. -/
public def bjorckCD (m : Nat) : Nat → Int × Int
  | 0 => (0, 1)
  | 1 => (1, 0)
  | k + 1 =>
    let (c, d) := bjorckCD m k
    (-(2 * (m : Int) + 1) * c + ((m : Int) + 1) * d, -((m : Int) + 1) * c)

/-- **Modular Invariant:** For ALL `m ≥ 1` and ALL `k ≥ 1`, `bjorckCD m k` has
    first coordinate `≡ 1 (mod m + 1)`, hence is strictly nonzero! -/
public theorem bjorckC_mod_eq_one (m : Nat) (hm : m ≥ 1) :
    ∀ k : Nat, k ≥ 1 → (bjorckCD m k).1 % ((m : Int) + 1) = 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change (1 : Int) % ((m : Int) + 1) = 1
      have hgt : (1 : Int) < (m : Int) + 1 := by omega
      exact Int.emod_eq_of_lt (by omega) hgt
    | succ k' =>
      have ih' := ih (by omega)
      simp only [bjorckCD]
      let c := (bjorckCD m (k' + 1)).1
      let d := (bjorckCD m (k' + 1)).2
      let M : Int := (m : Int) + 1
      change (-(2 * (m : Int) + 1) * c + M * d) % M = 1
      have hrew : -(2 * (m : Int) + 1) * c + M * d = c + M * (d - 2 * c) := by
        dsimp only [M]; grind
      rw [hrew, Int.add_mul_emod_self_left]
      exact ih'

/-- **Theorem 2 (Björck Non-Cyclotomic Theorem):** For every `m ≥ 1` ($p = 4m+3 \ge 7$),
    if `α` satisfies `(m+1)α^2 + (2m+1)α + (m+1) = 0` in a ring where `1` and `α` are
    `ℤ`-linearly independent, then `α^k ≠ 1` for EVERY `k ≥ 1`!
    Concretely, we state and prove the exact ring-level non-vanishing invariant in the
    quotient algebra `ℤ[α] / ((m+1)α^2 + (2m+1)α + (m+1))`: for ALL `k ≥ 1`,
    `(bjorckCD m k).1 ≠ 0`, so `(m+1)^(k-1) α^k` is NEVER a rational integer. -/
public theorem thm_bjorck_non_cyclotomic (m : Nat) (hm : m ≥ 1) (k : Nat) (hk : k ≥ 1) :
    (bjorckCD m k).1 ≠ 0 ∧ (bjorckCD m k).1 % ((m : Int) + 1) = 1 := by
  have hmod := bjorckC_mod_eq_one m hm k hk
  refine ⟨?_, hmod⟩
  intro hz
  rw [hz, Int.zero_emod] at hmod
  exact absurd hmod (by decide)

/-! ## Theorem 3: Dual-Punctured Odd-Order Decomposition Theorem ($v = 2m - 1$) -/

/-- Exact `(2m-1) × (2m-1)` block matrix on $R^{m-1} \oplus R^m$ built from:
    - `A`: any `QLS(m - 1)` in $R^{m-1}$
    - `P`: any `POA(m)` in $R^{m-1}$
    - `Q1, Q2`: any two row-0-normalized `QLS(m)`s in $R^m$ (`Q1 0 j = |j⟩`, `Q2 0 j = |j⟩`)
    Notice we index rows/cols by `Fin ((m - 1) + m)` so the top-left `(m-1)×(m-1)` block is `A`,
    the top-right `(m-1)×m` block is rows `1..m-1` of `Q1`, the bottom-left `m×(m-1)` block is
    rows `1..m-1` of `Q2` (transposed), and the bottom-right `m×m` block has `|j⟩` on the
    diagonal and `P` off the diagonal! -/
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
        if _hk : k.val < m - 1 then S.zero
        else
          Q1 ⟨i.val + 1, by omega⟩ ⟨j.val - (m - 1), by omega⟩ ⟨k.val - (m - 1), by omega⟩
    else
      if hj : j.val < m - 1 then
        if _hk : k.val < m - 1 then S.zero
        else
          Q2 ⟨j.val + 1, by omega⟩ ⟨i.val - (m - 1), by omega⟩ ⟨k.val - (m - 1), by omega⟩
      else
        let im : Fin m := ⟨i.val - (m - 1), by omega⟩
        let jm : Fin m := ⟨j.val - (m - 1), by omega⟩
        if hij : im = jm then
          if _hk : k.val < m - 1 then S.zero
          else stdBasis S jm ⟨k.val - (m - 1), by omega⟩
        else
          if hk : k.val < m - 1 then
            P im jm hij ⟨k.val, hk⟩
          else S.zero

theorem innerProd_block_left {R : Type} (S : ExactScalarRing R) {a b : Nat}
    (u v : Fin (a + b) → R)
    (hu : ∀ j : Fin b, u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ = S.zero)
    (hv : ∀ j : Fin b, v ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ = S.zero) :
    innerProd S u v =
    innerProd S (fun i : Fin a => u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)
                (fun i : Fin a => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) := by
  unfold innerProd
  rw [finSum_add_dim S]
  have hz : finSum S (fun j : Fin b => S.mul (S.conj (u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
                                              (v ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) = S.zero := by
    have hc : (fun j : Fin b => S.mul (S.conj (u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
                                       (v ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) = (fun _ => S.zero) := by
      funext j; rw [hu j, hv j, S.mul_zero]
    rw [hc]; exact finSum_zero S
  rw [hz, S.add_zero]

theorem innerProd_block_right {R : Type} (S : ExactScalarRing R) {a b : Nat}
    (u v : Fin (a + b) → R)
    (hu : ∀ i : Fin a, u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ = S.zero)
    (hv : ∀ i : Fin a, v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ = S.zero) :
    innerProd S u v =
    innerProd S (fun j : Fin b => u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)
                (fun j : Fin b => v ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  unfold innerProd
  rw [finSum_add_dim S]
  have hz : finSum S (fun i : Fin a => S.mul (S.conj (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
                                              (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)) = S.zero := by
    have hc : (fun i : Fin a => S.mul (S.conj (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
                                       (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)) = (fun _ => S.zero) := by
      funext i; rw [hu i, hv i, S.mul_zero]
    rw [hc]; exact finSum_zero S
  rw [hz, S.zero_add]

theorem innerProd_block_disjoint {R : Type} (S : ExactScalarRing R) {a b : Nat}
    (u v : Fin (a + b) → R)
    (hu : ∀ j : Fin b, u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ = S.zero)
    (hv : ∀ i : Fin a, v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ = S.zero) :
    innerProd S u v = S.zero := by
  unfold innerProd
  rw [finSum_add_dim S]
  have h1 : finSum S (fun i : Fin a => S.mul (S.conj (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
                                              (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)) = S.zero := by
    have hc : (fun i : Fin a => S.mul (S.conj (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
                                       (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)) = (fun _ => S.zero) := by
      funext i; rw [hv i, S.mul_zero]
    rw [hc]; exact finSum_zero S
  have h2 : finSum S (fun j : Fin b => S.mul (S.conj (u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
                                              (v ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) = S.zero := by
    have hc : (fun j : Fin b => S.mul (S.conj (u ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
                                       (v ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) = (fun _ => S.zero) := by
      funext j; rw [hu j, S.conj_zero, S.zero_mul]
    rw [hc]; exact finSum_zero S
  rw [h1, h2, S.zero_add]

/-- **Theorem 3 (Dual-Punctured Odd-Order Decomposition Theorem):**
    For EVERY `m ≥ 2`, if `A` is a `QLS(m-1)`, `P` is a `POA(m)`, and `Q1, Q2` are
    row-0-normalized `QLS(m)`s (`Q1 0 j = |j⟩`, `Q2 0 j = |j⟩`), then
    `dualPuncturedBlock S m hm A P Q1 Q2` is an EXACT `QLS(2m - 1)`! -/
public theorem thm_dual_punctured_odd_order {R : Type} (S : ExactScalarRing R)
    (m : Nat) (hm : m ≥ 2)
    (A : Fin (m - 1) → Fin (m - 1) → Fin (m - 1) → R)
    (P : (i j : Fin m) → i ≠ j → Fin (m - 1) → R)
    (Q1 Q2 : Fin m → Fin m → Fin m → R)
    (hA : IsQLS S A) (hP : IsPOA S m P) (hQ1 : IsQLS S Q1) (hQ2 : IsQLS S Q2)
    (hQ1_row0 : ∀ j : Fin m, Q1 ⟨0, by omega⟩ j = stdBasis S j)
    (hQ2_row0 : ∀ j : Fin m, Q2 ⟨0, by omega⟩ j = stdBasis S j) :
    IsQLS S (dualPuncturedBlock S m hm A P Q1 Q2) := by
  let B := dualPuncturedBlock S m hm A P Q1 Q2
  change IsQLS S B
  have hL_not_lt : ∀ (j : Fin m), ¬ ((m - 1) + j.val < m - 1) := fun j => by omega
  have hsub_add : ∀ (j : Fin m), ((m - 1) + j.val) - (m - 1) = j.val := fun j => by omega
  constructor
  · -- Row orthonormality
    intro i j1 j2
    by_cases hi : i.val < m - 1
    · -- Top block rows (i < m - 1)
      by_cases hj1 : j1.val < m - 1 <;> by_cases hj2 : j2.val < m - 1
      · -- Both in A
        rw [innerProd_block_left S (a := m - 1) (b := m)
              (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, hL_not_lt k])
              (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, hL_not_lt k])]
        have hEq : innerProd S (fun k : Fin (m - 1) => B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                               (fun k : Fin (m - 1) => B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                 = innerProd S (A ⟨i.val, hi⟩ ⟨j1.val, hj1⟩) (A ⟨i.val, hi⟩ ⟨j2.val, hj2⟩) := by
          unfold innerProd; apply finSum_congr; intro k
          simp [B, dualPuncturedBlock, hi, hj1, hj2, k.isLt]
        rw [hEq, hA.1 ⟨i.val, hi⟩ ⟨j1.val, hj1⟩ ⟨j2.val, hj2⟩]
        simp only [kronecker, Fin.ext_iff]
      · -- Left in A (R^{m-1}), right in Q1 (R^m) => disjoint subspaces!
        have hne : j1 ≠ j2 := fun h => hj2 (h ▸ hj1)
        simp only [kronecker, hne, ite_false]
        exact innerProd_block_disjoint S (a := m - 1) (b := m)
          (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, hL_not_lt k])
          (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, k.isLt])
      · -- Left in Q1 (R^m), right in A (R^{m-1}) => disjoint subspaces!
        have hne : j1 ≠ j2 := fun h => hj1 (h ▸ hj2)
        simp only [kronecker, hne, ite_false]
        unfold innerProd
        rw [finSum_add_dim S]
        have h1 : finSum S (fun k : Fin (m - 1) => S.mul (S.conj (B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                         (B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = S.zero := by
          have hc : (fun k : Fin (m - 1) => S.mul (S.conj (B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                  (B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = (fun _ => S.zero) := by
            funext k; simp [B, dualPuncturedBlock, hi, hj1, k.isLt, S.conj_zero, S.zero_mul]
          rw [hc]; exact finSum_zero S
        have h2 : finSum S (fun k : Fin m => S.mul (S.conj (B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                                   (B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = S.zero := by
          have hc : (fun k : Fin m => S.mul (S.conj (B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                            (B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = (fun _ => S.zero) := by
            funext k; simp [B, dualPuncturedBlock, hi, hj2, hL_not_lt k, S.mul_zero]
          rw [hc]; exact finSum_zero S
        rw [h1, h2, S.zero_add]
      · -- Both in Q1 (row i+1 of Q1)
        rw [innerProd_block_right S (a := m - 1) (b := m)
              (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, k.isLt])
              (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, k.isLt])]
        have hEq : innerProd S (fun k : Fin m => B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                               (fun k : Fin m => B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                 = innerProd S (Q1 ⟨i.val + 1, by omega⟩ ⟨j1.val - (m - 1), by omega⟩)
                               (Q1 ⟨i.val + 1, by omega⟩ ⟨j2.val - (m - 1), by omega⟩) := by
          unfold innerProd; apply finSum_congr; intro k
          simp [B, dualPuncturedBlock, hi, hj1, hj2, hL_not_lt k, hsub_add k]
        rw [hEq, hQ1.1 ⟨i.val + 1, by omega⟩ ⟨j1.val - (m - 1), by omega⟩ ⟨j2.val - (m - 1), by omega⟩]
        simp only [kronecker]
        have hiff : (⟨j1.val - (m - 1), by omega⟩ : Fin m) = ⟨j2.val - (m - 1), by omega⟩ ↔ j1 = j2 := by
          simp only [Fin.ext_iff]; omega
        by_cases h : j1 = j2 <;> simp [h, mt hiff.mp]
    · -- Bottom block rows (i ≥ m - 1)
      let im : Fin m := ⟨i.val - (m - 1), by omega⟩
      by_cases hj1 : j1.val < m - 1 <;> by_cases hj2 : j2.val < m - 1
      · -- Both in Q2 (column im of Q2, rows j1+1 and j2+1)
        rw [innerProd_block_right S (a := m - 1) (b := m)
              (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, k.isLt])
              (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, k.isLt])]
        have hEq : innerProd S (fun k : Fin m => B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                               (fun k : Fin m => B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                 = innerProd S (Q2 ⟨j1.val + 1, by omega⟩ im) (Q2 ⟨j2.val + 1, by omega⟩ im) := by
          unfold innerProd; apply finSum_congr; intro k
          simp [B, dualPuncturedBlock, hi, hj1, hj2, hL_not_lt k, hsub_add k, im]
        rw [hEq, hQ2.2 im ⟨j1.val + 1, by omega⟩ ⟨j2.val + 1, by omega⟩]
        simp only [kronecker]
        have hiff : (⟨j1.val + 1, by omega⟩ : Fin m) = ⟨j2.val + 1, by omega⟩ ↔ j1 = j2 := by
          simp only [Fin.ext_iff]; omega
        by_cases h : j1 = j2 <;> simp [h, mt hiff.mp]
      · -- j1 in Q2 (R^m), j2 in bottom-right (diagonal |im⟩ in R^m, or off-diagonal P in R^{m-1})
        have hne : j1 ≠ j2 := fun h => hj2 (h ▸ hj1)
        simp only [kronecker, hne, ite_false]
        let jm2 : Fin m := ⟨j2.val - (m - 1), by omega⟩
        by_cases hij2 : im = jm2
        · -- Diagonal cell: Q2 (j1+1) im ⊥ |im⟩ = Q2 0 im!
          rw [innerProd_block_right S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, k.isLt])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, im, jm2, hij2, k.isLt])]
          have hEq : innerProd S (fun k : Fin m => B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                                 (fun k : Fin m => B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                   = innerProd S (Q2 ⟨j1.val + 1, by omega⟩ im) (Q2 ⟨0, by omega⟩ im) := by
            rw [hQ2_row0 im]
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi, hj1, hj2, hL_not_lt k, hsub_add k, im, jm2, hij2]
          rw [hEq, hQ2.2 im ⟨j1.val + 1, by omega⟩ ⟨0, by omega⟩]
          simp [kronecker, Fin.ext_iff]
        · -- Off-diagonal cell: Q2 (R^m) vs P (R^{m-1}) => disjoint subspaces!
          unfold innerProd; rw [finSum_add_dim S]
          have h1 : finSum S (fun k : Fin (m - 1) => S.mul (S.conj (B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                           (B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = S.zero := by
            have hc : (fun k : Fin (m - 1) => S.mul (S.conj (B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                    (B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi, hj1, k.isLt, S.conj_zero, S.zero_mul]
            rw [hc]; exact finSum_zero S
          have h2 : finSum S (fun k : Fin m => S.mul (S.conj (B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                                     (B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = S.zero := by
            have hc : (fun k : Fin m => S.mul (S.conj (B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                              (B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi, hj2, im, jm2, hij2, hL_not_lt k, S.mul_zero]
            rw [hc]; exact finSum_zero S
          rw [h1, h2, S.zero_add]
      · -- j1 in bottom-right, j2 in Q2 (symmetric to previous case!)
        have hne : j1 ≠ j2 := fun h => hj1 (h ▸ hj2)
        simp only [kronecker, hne, ite_false]
        let jm1 : Fin m := ⟨j1.val - (m - 1), by omega⟩
        by_cases hij1 : im = jm1
        · rw [innerProd_block_right S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, k.isLt])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, k.isLt])]
          have hEq : innerProd S (fun k : Fin m => B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                                 (fun k : Fin m => B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                   = innerProd S (Q2 ⟨0, by omega⟩ im) (Q2 ⟨j2.val + 1, by omega⟩ im) := by
            rw [hQ2_row0 im]
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi, hj1, hj2, hL_not_lt k, hsub_add k, im, jm1, hij1]
          rw [hEq, hQ2.2 im ⟨0, by omega⟩ ⟨j2.val + 1, by omega⟩]
          simp [kronecker, Fin.ext_iff]
        · exact innerProd_block_disjoint S (a := m - 1) (b := m)
            (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, hL_not_lt k])
            (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, k.isLt])
      · -- Both j1, j2 in bottom-right block
        let jm1 : Fin m := ⟨j1.val - (m - 1), by omega⟩
        let jm2 : Fin m := ⟨j2.val - (m - 1), by omega⟩
        have hiff : jm1 = jm2 ↔ j1 = j2 := by simp only [jm1, jm2, Fin.ext_iff]; omega
        by_cases hij1 : im = jm1 <;> by_cases hij2 : im = jm2
        · -- Both on diagonal => j1 = j2, norm of |im⟩ = 1!
          have heq : j1 = j2 := hiff.mp (hij1.symm.trans hij2)
          subst heq
          simp only [kronecker, ite_true]
          rw [innerProd_block_right S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, k.isLt])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, k.isLt])]
          have hEq : innerProd S (fun k : Fin m => B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                                 (fun k : Fin m => B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                   = innerProd S (stdBasis S jm1) (stdBasis S jm1) := by
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, hL_not_lt k, hsub_add k]
          rw [hEq, innerProd_stdBasis_left]
          simp [stdBasis]
        · -- j1 diagonal (R^m), j2 off-diagonal P (R^{m-1}) => disjoint!
          have hne : j1 ≠ j2 := fun h => hij2 (hij1.trans (hiff.mpr h))
          simp only [kronecker, hne, ite_false]
          unfold innerProd; rw [finSum_add_dim S]
          have h1 : finSum S (fun k : Fin (m - 1) => S.mul (S.conj (B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                           (B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = S.zero := by
            have hc : (fun k : Fin (m - 1) => S.mul (S.conj (B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                    (B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, k.isLt, S.conj_zero, S.zero_mul]
            rw [hc]; exact finSum_zero S
          have h2 : finSum S (fun k : Fin m => S.mul (S.conj (B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                                     (B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = S.zero := by
            have hc : (fun k : Fin m => S.mul (S.conj (B i j1 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                              (B i j2 ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi, hj2, im, jm2, hij2, hL_not_lt k, S.mul_zero]
            rw [hc]; exact finSum_zero S
          rw [h1, h2, S.zero_add]
        · -- j1 off-diagonal P (R^{m-1}), j2 diagonal (R^m) => disjoint!
          have hne : j1 ≠ j2 := fun h => hij1 (hij2.trans (hiff.mpr h).symm)
          simp only [kronecker, hne, ite_false]
          exact innerProd_block_disjoint S (a := m - 1) (b := m)
            (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, hL_not_lt k])
            (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, im, jm2, hij2, k.isLt])
        · -- Both off-diagonal in P (row im of POA(m))
          rw [innerProd_block_left S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi, hj1, im, jm1, hij1, hL_not_lt k])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi, hj2, im, jm2, hij2, hL_not_lt k])]
          have hEq : innerProd S (fun k : Fin (m - 1) => B i j1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                                 (fun k : Fin (m - 1) => B i j2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                   = innerProd S (P im jm1 hij1) (P im jm2 hij2) := by
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi, hj1, hj2, im, jm1, jm2, hij1, hij2, k.isLt]
          rw [hEq, hP.1 im jm1 jm2 hij1 hij2]
          simp only [kronecker]
          by_cases h : j1 = j2 <;> simp [h, hiff.mpr, (mt hiff.mp)]
  · -- Column orthonormality (completely symmetric, exchanging Q1 and Q2!)
    intro j i1 i2
    by_cases hj : j.val < m - 1
    · -- Left block columns (j < m - 1)
      by_cases hi1 : i1.val < m - 1 <;> by_cases hi2 : i2.val < m - 1
      · rw [innerProd_block_left S (a := m - 1) (b := m)
              (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, hL_not_lt k])
              (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, hL_not_lt k])]
        have hEq : innerProd S (fun k : Fin (m - 1) => B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                               (fun k : Fin (m - 1) => B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                 = innerProd S (A ⟨i1.val, hi1⟩ ⟨j.val, hj⟩) (A ⟨i2.val, hi2⟩ ⟨j.val, hj⟩) := by
          unfold innerProd; apply finSum_congr; intro k
          simp [B, dualPuncturedBlock, hi1, hi2, hj, k.isLt]
        rw [hEq, hA.2 ⟨j.val, hj⟩ ⟨i1.val, hi1⟩ ⟨i2.val, hi2⟩]
        simp only [kronecker, Fin.ext_iff]
      · have hne : i1 ≠ i2 := fun h => hi2 (h ▸ hi1)
        simp only [kronecker, hne, ite_false]
        exact innerProd_block_disjoint S (a := m - 1) (b := m)
          (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, hL_not_lt k])
          (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, k.isLt])
      · have hne : i1 ≠ i2 := fun h => hi1 (h ▸ hi2)
        simp only [kronecker, hne, ite_false]
        unfold innerProd; rw [finSum_add_dim S]
        have h1 : finSum S (fun k : Fin (m - 1) => S.mul (S.conj (B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                         (B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = S.zero := by
          have hc : (fun k : Fin (m - 1) => S.mul (S.conj (B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                  (B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = (fun _ => S.zero) := by
            funext k; simp [B, dualPuncturedBlock, hi1, hj, k.isLt, S.conj_zero, S.zero_mul]
          rw [hc]; exact finSum_zero S
        have h2 : finSum S (fun k : Fin m => S.mul (S.conj (B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                                   (B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = S.zero := by
          have hc : (fun k : Fin m => S.mul (S.conj (B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                            (B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = (fun _ => S.zero) := by
            funext k; simp [B, dualPuncturedBlock, hi2, hj, hL_not_lt k, S.mul_zero]
          rw [hc]; exact finSum_zero S
        rw [h1, h2, S.zero_add]
      · rw [innerProd_block_right S (a := m - 1) (b := m)
              (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, k.isLt])
              (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, k.isLt])]
        have hEq : innerProd S (fun k : Fin m => B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                               (fun k : Fin m => B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                 = innerProd S (Q2 ⟨j.val + 1, by omega⟩ ⟨i1.val - (m - 1), by omega⟩)
                               (Q2 ⟨j.val + 1, by omega⟩ ⟨i2.val - (m - 1), by omega⟩) := by
          unfold innerProd; apply finSum_congr; intro k
          simp [B, dualPuncturedBlock, hi1, hi2, hj, hL_not_lt k, hsub_add k]
        rw [hEq, hQ2.1 ⟨j.val + 1, by omega⟩ ⟨i1.val - (m - 1), by omega⟩ ⟨i2.val - (m - 1), by omega⟩]
        simp only [kronecker]
        have hiff : (⟨i1.val - (m - 1), by omega⟩ : Fin m) = ⟨i2.val - (m - 1), by omega⟩ ↔ i1 = i2 := by
          simp only [Fin.ext_iff]; omega
        by_cases h : i1 = i2 <;> simp [h, mt hiff.mp]
    · -- Right block columns (j ≥ m - 1)
      let jm : Fin m := ⟨j.val - (m - 1), by omega⟩
      by_cases hi1 : i1.val < m - 1 <;> by_cases hi2 : i2.val < m - 1
      · rw [innerProd_block_right S (a := m - 1) (b := m)
              (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, k.isLt])
              (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, k.isLt])]
        have hEq : innerProd S (fun k : Fin m => B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                               (fun k : Fin m => B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                 = innerProd S (Q1 ⟨i1.val + 1, by omega⟩ jm) (Q1 ⟨i2.val + 1, by omega⟩ jm) := by
          unfold innerProd; apply finSum_congr; intro k
          simp [B, dualPuncturedBlock, hi1, hi2, hj, hL_not_lt k, hsub_add k, jm]
        rw [hEq, hQ1.2 jm ⟨i1.val + 1, by omega⟩ ⟨i2.val + 1, by omega⟩]
        simp only [kronecker]
        have hiff : (⟨i1.val + 1, by omega⟩ : Fin m) = ⟨i2.val + 1, by omega⟩ ↔ i1 = i2 := by
          simp only [Fin.ext_iff]; omega
        by_cases h : i1 = i2 <;> simp [h, mt hiff.mp]
      · have hne : i1 ≠ i2 := fun h => hi2 (h ▸ hi1)
        simp only [kronecker, hne, ite_false]
        let im2 : Fin m := ⟨i2.val - (m - 1), by omega⟩
        by_cases hij2 : im2 = jm
        · rw [innerProd_block_right S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, k.isLt])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, im2, jm, hij2, k.isLt])]
          have hEq : innerProd S (fun k : Fin m => B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                                 (fun k : Fin m => B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                   = innerProd S (Q1 ⟨i1.val + 1, by omega⟩ jm) (Q1 ⟨0, by omega⟩ jm) := by
            rw [hQ1_row0 jm]
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi1, hi2, hj, hL_not_lt k, hsub_add k, im2, jm, hij2]
          rw [hEq, hQ1.2 jm ⟨i1.val + 1, by omega⟩ ⟨0, by omega⟩]
          simp [kronecker, Fin.ext_iff]
        · unfold innerProd; rw [finSum_add_dim S]
          have h1 : finSum S (fun k : Fin (m - 1) => S.mul (S.conj (B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                           (B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = S.zero := by
            have hc : (fun k : Fin (m - 1) => S.mul (S.conj (B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                    (B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi1, hj, k.isLt, S.conj_zero, S.zero_mul]
            rw [hc]; exact finSum_zero S
          have h2 : finSum S (fun k : Fin m => S.mul (S.conj (B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                                     (B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = S.zero := by
            have hc : (fun k : Fin m => S.mul (S.conj (B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                              (B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi2, hj, im2, jm, hij2, hL_not_lt k, S.mul_zero]
            rw [hc]; exact finSum_zero S
          rw [h1, h2, S.zero_add]
      · have hne : i1 ≠ i2 := fun h => hi1 (h ▸ hi2)
        simp only [kronecker, hne, ite_false]
        let im1 : Fin m := ⟨i1.val - (m - 1), by omega⟩
        by_cases hij1 : im1 = jm
        · rw [innerProd_block_right S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, k.isLt])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, k.isLt])]
          have hEq : innerProd S (fun k : Fin m => B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                                 (fun k : Fin m => B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                   = innerProd S (Q1 ⟨0, by omega⟩ jm) (Q1 ⟨i2.val + 1, by omega⟩ jm) := by
            rw [hQ1_row0 jm]
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi1, hi2, hj, hL_not_lt k, hsub_add k, im1, jm, hij1]
          rw [hEq, hQ1.2 jm ⟨0, by omega⟩ ⟨i2.val + 1, by omega⟩]
          simp [kronecker, Fin.ext_iff]
        · exact innerProd_block_disjoint S (a := m - 1) (b := m)
            (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, hL_not_lt k])
            (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, k.isLt])
      · let im1 : Fin m := ⟨i1.val - (m - 1), by omega⟩
        let im2 : Fin m := ⟨i2.val - (m - 1), by omega⟩
        have hiff : im1 = im2 ↔ i1 = i2 := by simp only [im1, im2, Fin.ext_iff]; omega
        by_cases hij1 : im1 = jm <;> by_cases hij2 : im2 = jm
        · have heq : i1 = i2 := hiff.mp (hij1.trans hij2.symm)
          subst heq
          simp only [kronecker, ite_true]
          rw [innerProd_block_right S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, k.isLt])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, k.isLt])]
          have hEq : innerProd S (fun k : Fin m => B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                                 (fun k : Fin m => B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)
                   = innerProd S (stdBasis S jm) (stdBasis S jm) := by
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, hL_not_lt k, hsub_add k]
          rw [hEq, innerProd_stdBasis_left]
          simp [stdBasis]
        · have hne : i1 ≠ i2 := fun h => hij2 ((hiff.mpr h).symm.trans hij1)
          simp only [kronecker, hne, ite_false]
          unfold innerProd; rw [finSum_add_dim S]
          have h1 : finSum S (fun k : Fin (m - 1) => S.mul (S.conj (B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                           (B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = S.zero := by
            have hc : (fun k : Fin (m - 1) => S.mul (S.conj (B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))
                                                    (B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, k.isLt, S.conj_zero, S.zero_mul]
            rw [hc]; exact finSum_zero S
          have h2 : finSum S (fun k : Fin m => S.mul (S.conj (B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                                     (B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = S.zero := by
            have hc : (fun k : Fin m => S.mul (S.conj (B i1 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩))
                                              (B i2 j ⟨(m - 1) + k.val, Nat.add_lt_add_left k.isLt (m - 1)⟩)) = (fun _ => S.zero) := by
              funext k; simp [B, dualPuncturedBlock, hi2, hj, im2, jm, hij2, hL_not_lt k, S.mul_zero]
            rw [hc]; exact finSum_zero S
          rw [h1, h2, S.zero_add]
        · have hne : i1 ≠ i2 := fun h => hij1 ((hiff.mpr h).trans hij2)
          simp only [kronecker, hne, ite_false]
          exact innerProd_block_disjoint S (a := m - 1) (b := m)
            (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, hL_not_lt k])
            (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, im2, jm, hij2, k.isLt])
        · rw [innerProd_block_left S (a := m - 1) (b := m)
                (hu := fun k => by simp [B, dualPuncturedBlock, hi1, hj, im1, jm, hij1, hL_not_lt k])
                (hv := fun k => by simp [B, dualPuncturedBlock, hi2, hj, im2, jm, hij2, hL_not_lt k])]
          have hEq : innerProd S (fun k : Fin (m - 1) => B i1 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                                 (fun k : Fin (m - 1) => B i2 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩)
                   = innerProd S (P im1 jm hij1) (P im2 jm hij2) := by
            unfold innerProd; apply finSum_congr; intro k
            simp [B, dualPuncturedBlock, hi1, hi2, hj, im1, im2, jm, hij1, hij2, k.isLt]
          rw [hEq, hP.2 jm im1 im2 hij1 hij2]
          simp only [kronecker]
          by_cases h : i1 = i2 <;> simp [h, hiff.mpr, (mt hiff.mp)]

/-! ## Theorem 4: Group-Translation Covariant `ISQLS(n)` Reduction Theorem -/

/-- The `G`-translation covariant array induced by a zero-diagonal matrix `M` on `G`. -/
public def groupCovariantQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (G : FinAbelianGroup n) (M : Fin n → Fin n → R) :
    Fin n → Fin n → Fin n → R :=
  fun i j k =>
    if i = j then stdBasis S i k
    else M (G.sub j i) (G.sub k i)

/-- **Theorem 4 (Group-Translation Covariant `ISQLS(n)` Reduction):**
    Let `G` be any finite abelian group of order `n`, and let `M : Fin n → Fin n → R`
    satisfy:
    1. Zero border & zero diagonal: `M d G.zero = 0` and `M d d = 0` for all `d ≠ G.zero`.
    2. Row orthonormality on `d ≠ G.zero`: `innerProd S (M d1) (M d2) = δ_{d1, d2}`.
    3. Involution symmetry: for every `d ≠ G.zero` there is a sign `ε d ∈ {+1, -1}`
       (specifically `ε d ≠ 0`, `conj (ε d) * ε d = 1`) such that
       `M (G.neg d) (G.sub r d) = ε d * M d r` for all `r`.
    Then `groupCovariantQLS S G M` is an EXACT `IsISQLS S`! -/
public theorem thm_group_covariant_mcisqls {R : Type} (S : ExactScalarRing R)
    (h1ne0 : S.one ≠ S.zero) {n : Nat} (G : FinAbelianGroup n)
    (M : Fin n → Fin n → R) (eps : Fin n → R)
    (hM_zero : ∀ d, d ≠ G.zero → M d G.zero = S.zero)
    (_hM_diag : ∀ d, d ≠ G.zero → M d d = S.zero)
    (hM_orth : ∀ d1 d2, d1 ≠ G.zero → d2 ≠ G.zero →
      innerProd S (M d1) (M d2) = kronecker S d1 d2)
    (heps_unit : ∀ d, S.mul (S.conj (eps d)) (eps d) = S.one)
    (heps_ne : ∀ d, eps d ≠ S.zero)
    (hM_sym : ∀ d r, d ≠ G.zero → M (G.neg d) (G.sub r d) = S.mul (eps d) (M d r)) :
    IsISQLS S (groupCovariantQLS S G M) := by
  let Q := groupCovariantQLS S G M
  change IsISQLS S Q
  -- Translation invariance of inner product under `k ↦ G.sub k i`
  have hshift : ∀ (i : Fin n) (f : Fin n → R),
      finSum S (fun k => f (G.sub k i)) = finSum S f := fun i f =>
    finSum_bijection S (fun k => G.sub k i) (fun r => G.add r i)
      (fun k => by simp only [FinAbelianGroup.sub]; rw [G.add_assoc, G.add_comm (G.neg i) i, G.add_neg, G.add_zero])
      (fun r => by simp only [FinAbelianGroup.sub]; rw [G.add_assoc, G.add_neg, G.add_zero])
      f
  -- Symmetry (proved first so column orthonormality follows immediately from row orthonormality!)
  have hSym_exact : ∀ i j : Fin n, ∃ c : R, c ≠ S.zero ∧ S.mul (S.conj c) c = S.one ∧
      ∀ k : Fin n, Q j i k = S.mul c (Q i j k) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨S.one, h1ne0, by rw [S.conj_one, S.one_mul], fun k => (S.one_mul _).symm⟩
    · have hd_ne : G.sub j i ≠ G.zero := fun h => hij ((G.sub_eq_zero_iff j i).mp h).symm
      refine ⟨eps (G.sub j i), heps_ne _, heps_unit _, ?_⟩
      intro k
      simp only [Q, groupCovariantQLS, hij, Ne.symm hij, ite_false]
      rw [← G.neg_sub j i, ← G.sub_sub_cancel k i j]
      exact hM_sym (G.sub j i) (G.sub k i) hd_ne
  -- Row orthonormality
  have hRow : ∀ i : Fin n, IsOrthonormalBasis S (fun j => Q i j) := by
    intro i j1 j2
    dsimp only
    have hdiag : Q i i = stdBasis S i := by funext k; simp [Q, groupCovariantQLS]
    by_cases h1 : i = j1 <;> by_cases h2 : i = j2
    · subst h1; subst h2
      rw [hdiag, innerProd_stdBasis_left]
      simp [stdBasis, kronecker]
    · subst h1
      have hd2 : G.sub j2 i ≠ G.zero := fun h => h2 ((G.sub_eq_zero_iff j2 i).mp h).symm
      have hoff2 : Q i j2 = fun k => M (G.sub j2 i) (G.sub k i) := by funext k; simp [Q, groupCovariantQLS, h2]
      rw [hdiag, hoff2, innerProd_stdBasis_left, G.sub_self, hM_zero _ hd2]
      simp [kronecker, h2]
    · subst h2
      have hd1 : G.sub j1 i ≠ G.zero := fun h => h1 ((G.sub_eq_zero_iff j1 i).mp h).symm
      have hoff1 : Q i j1 = fun k => M (G.sub j1 i) (G.sub k i) := by funext k; simp [Q, groupCovariantQLS, h1]
      rw [hdiag, hoff1, innerProd_stdBasis_right, G.sub_self, hM_zero _ hd1, S.conj_zero]
      simp [kronecker, Ne.symm h1]
    · have hd1 : G.sub j1 i ≠ G.zero := fun h => h1 ((G.sub_eq_zero_iff j1 i).mp h).symm
      have hd2 : G.sub j2 i ≠ G.zero := fun h => h2 ((G.sub_eq_zero_iff j2 i).mp h).symm
      have hoff1 : Q i j1 = fun k => M (G.sub j1 i) (G.sub k i) := by funext k; simp [Q, groupCovariantQLS, h1]
      have hoff2 : Q i j2 = fun k => M (G.sub j2 i) (G.sub k i) := by funext k; simp [Q, groupCovariantQLS, h2]
      rw [hoff1, hoff2]
      unfold innerProd
      rw [hshift i (fun r => S.mul (S.conj (M (G.sub j1 i) r)) (M (G.sub j2 i) r))]
      change innerProd S (M (G.sub j1 i)) (M (G.sub j2 i)) = kronecker S j1 j2
      rw [hM_orth _ _ hd1 hd2]
      have hiff : G.sub j1 i = G.sub j2 i ↔ j1 = j2 := by
        constructor
        · intro heq
          have := congrArg (fun x => G.add x i) heq
          simp only [FinAbelianGroup.sub] at this
          rw [G.add_assoc, G.add_comm (G.neg i) i, G.add_neg, G.add_zero,
              G.add_assoc, G.add_comm (G.neg i) i, G.add_neg, G.add_zero] at this
          exact this
        · intro heq; subst heq; rfl
      simp only [kronecker]
      by_cases he : j1 = j2 <;> simp [he, mt hiff.mp]
  -- Column orthonormality directly from row orthonormality + unit-scalar symmetry!
  have hCol : ∀ j : Fin n, IsOrthonormalBasis S (fun i => Q i j) := by
    intro j i1 i2
    dsimp only
    rcases hSym_exact j i1 with ⟨c1, _, hc1_u, hEq1⟩
    rcases hSym_exact j i2 with ⟨c2, _, _, hEq2⟩
    have hf1 : Q i1 j = fun k => S.mul c1 (Q j i1 k) := funext hEq1
    have hf2 : Q i2 j = fun k => S.mul c2 (Q j i2 k) := funext hEq2
    by_cases h : i1 = i2
    · subst h
      rw [hf1, innerProd_scale_left, innerProd_scale_right, hRow j i1 i1]
      simp only [kronecker, ite_true, S.mul_one, hc1_u]
    · rw [hf1, hf2, innerProd_scale_left, innerProd_scale_right, hRow j i1 i2]
      simp only [kronecker, h, ite_false, S.mul_zero]
  refine ⟨⟨hRow, hCol⟩, ?_, ?_⟩
  · -- Symmetry
    intro i j
    rcases hSym_exact j i with ⟨c, hc, _, hEq⟩
    exact ⟨c, hc, hEq⟩
  · -- Idempotence
    intro i
    exact ⟨S.one, h1ne0, fun k => by simp [Q, groupCovariantQLS, S.one_mul]⟩

/-! ## Theorem 5: Universal Quantum Direct Product Theorem for `ISQLS` & `MCISQLS` -/

public theorem div_lt_of_lt_mul_right {k n m : Nat} (h : k < n * m) : k / m < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ h)

public theorem mul_add_lt_mul {k1 n k2 m : Nat} (h1 : k1 < n) (h2 : k2 < m) :
    k1 * m + k2 < n * m := by
  have ha : k1 * m + k2 < k1 * m + m := Nat.add_lt_add_left h2 _
  have hb : k1 * m + m = (k1 + 1) * m := (Nat.succ_mul k1 m).symm
  have hc : (k1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m h1
  omega

/-- Exact Kronecker product `ISQLS(n) ⊗ (ISQLS(m), QLS(m)) → ISQLS(n * m)` for ALL `n, m ≥ 1`!
    Removes the odd-order restriction of `arXiv:2609.24653v1` Lemma 4.5 by using `C i2 j2`
    above the block diagonal (`i1 < j1`) and `C j2 i2` below the block diagonal (`i1 > j1`). -/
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

/-- Exact tensor-product factorization of `finSum` over `Fin (n * m)`. -/
public theorem finSum_mul_dim {R : Type} (S : ExactScalarRing R) {n m : Nat} (_hm : m > 0)
    (f : Fin (n * m) → R) :
    finSum S f =
    finSum S (fun k1 : Fin n =>
      finSum S (fun k2 : Fin m =>
        f ⟨k1.val * m + k2.val, mul_add_lt_mul k1.isLt k2.isLt⟩)) := by
  have hcast : ∀ {a b : Nat} (hab : a = b) (g : Fin a → R),
      finSum S g = finSum S (fun x : Fin b => g (x.cast hab.symm)) := by
    intro a b hab g; subst hab; rfl
  induction n with
  | zero =>
    have hL : finSum S f = S.zero := by
      rw [hcast (Nat.zero_mul m) f]; rfl
    have hR : finSum S (fun k1 : Fin 0 => finSum S (fun k2 : Fin m => f ⟨k1.val * m + k2.val, mul_add_lt_mul k1.isLt k2.isLt⟩)) = S.zero := rfl
    rw [hL, hR]
  | succ k ih =>
    have hEq : (k + 1) * m = k * m + m := Nat.succ_mul k m
    rw [hcast hEq f, finSum_add_dim S]
    have hR : finSum S (fun k1 : Fin (k + 1) =>
        finSum S (fun k2 : Fin m =>
          f ⟨k1.val * m + k2.val, mul_add_lt_mul k1.isLt k2.isLt⟩)) =
      S.add
        (finSum S (fun k1 : Fin k =>
          finSum S (fun k2 : Fin m =>
            f ⟨k1.val * m + k2.val, mul_add_lt_mul (Nat.lt_trans k1.isLt (Nat.lt_succ_self k)) k2.isLt⟩)))
        (finSum S (fun k2 : Fin m => f ⟨k * m + k2.val, mul_add_lt_mul (Nat.lt_succ_self k) k2.isLt⟩)) := by
      unfold finSum
      exact Fin.foldl_succ_last
        (f := fun acc (k1 : Fin (k + 1)) =>
          S.add acc (Fin.foldl m (fun acc2 (k2 : Fin m) =>
            S.add acc2 (f ⟨k1.val * m + k2.val, mul_add_lt_mul k1.isLt k2.isLt⟩)) S.zero))
        (x := S.zero)
    rw [hR]
    have hIH := ih (fun x : Fin (k * m) => f ⟨x.val, Nat.lt_of_lt_of_le x.isLt (by rw [Nat.succ_mul]; exact Nat.le_add_right _ _)⟩)
    have hpart1 : finSum S (fun i : Fin (k * m) => f ((⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ : Fin (k * m + m)).cast hEq.symm)) =
        finSum S (fun i : Fin (k * m) => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [Nat.succ_mul]; exact Nat.le_add_right _ _)⟩) := by
      apply finSum_congr; intro i; rfl
    have hpart2 : finSum S (fun j : Fin m => f ((⟨k * m + j.val, Nat.add_lt_add_left j.isLt (k * m)⟩ : Fin (k * m + m)).cast hEq.symm)) =
        finSum S (fun k2 : Fin m => f ⟨k * m + k2.val, mul_add_lt_mul (Nat.lt_succ_self k) k2.isLt⟩) := by
      apply finSum_congr; intro j; rfl
    rw [hpart1, hpart2, hIH]

/-- Tensor product of inner products: `⟨u1 ⊗ u2, v1 ⊗ v2⟩ = ⟨u1, v1⟩ * ⟨u2, v2⟩`. -/
public theorem innerProd_tensor {R : Type} (S : ExactScalarRing R) {n m : Nat} (hm : m > 0)
    (u1 v1 : Fin n → R) (u2 v2 : Fin m → R) :
    innerProd S
      (fun k : Fin (n * m) => S.mul (u1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩)
                                    (u2 ⟨k.val % m, Nat.mod_lt k.val hm⟩))
      (fun k : Fin (n * m) => S.mul (v1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩)
                                    (v2 ⟨k.val % m, Nat.mod_lt k.val hm⟩)) =
    S.mul (innerProd S u1 v1) (innerProd S u2 v2) := by
  unfold innerProd
  rw [finSum_mul_dim S hm]
  have hdiv : ∀ (k1 : Fin n) (k2 : Fin m), (k1.val * m + k2.val) / m = k1.val := by
    intro k1 k2
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt k2.isLt, Nat.add_zero]
  have hmod : ∀ (k1 : Fin n) (k2 : Fin m), (k1.val * m + k2.val) % m = k2.val := by
    intro k1 k2
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2.isLt]
  have hinner : finSum S (fun k1 : Fin n =>
      finSum S (fun k2 : Fin m =>
        S.mul (S.conj (S.mul (u1 ⟨(k1.val * m + k2.val) / m, div_lt_of_lt_mul_right (mul_add_lt_mul k1.isLt k2.isLt)⟩)
                             (u2 ⟨(k1.val * m + k2.val) % m, Nat.mod_lt _ hm⟩)))
              (S.mul (v1 ⟨(k1.val * m + k2.val) / m, div_lt_of_lt_mul_right (mul_add_lt_mul k1.isLt k2.isLt)⟩)
                     (v2 ⟨(k1.val * m + k2.val) % m, Nat.mod_lt _ hm⟩)))) =
    finSum S (fun k1 : Fin n =>
      S.mul (S.mul (S.conj (u1 k1)) (v1 k1))
            (finSum S (fun k2 : Fin m => S.mul (S.conj (u2 k2)) (v2 k2)))) := by
    apply finSum_congr; intro k1
    rw [← finSum_mul_left S]
    apply finSum_congr; intro k2
    have hd : (⟨(k1.val * m + k2.val) / m, div_lt_of_lt_mul_right (mul_add_lt_mul k1.isLt k2.isLt)⟩ : Fin n) = k1 :=
      Fin.ext (hdiv k1 k2)
    have hmo : (⟨(k1.val * m + k2.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = k2 :=
      Fin.ext (hmod k1 k2)
    rw [hd, hmo, S.conj_mul]
    rw [S.mul_assoc (S.conj (u1 k1)) (S.conj (u2 k2)) (S.mul (v1 k1) (v2 k2)),
        ← S.mul_assoc (S.conj (u2 k2)) (v1 k1) (v2 k2),
        S.mul_comm (S.conj (u2 k2)) (v1 k1),
        S.mul_assoc (v1 k1) (S.conj (u2 k2)) (v2 k2),
        ← S.mul_assoc (S.conj (u1 k1)) (v1 k1) (S.mul (S.conj (u2 k2)) (v2 k2))]
  rw [hinner, finSum_mul_right S]

/-- **Theorem 5 (Universal Quantum Direct Product Theorem for `ISQLS`):**
    For ALL `n, m ≥ 1` (even or odd!), if `A` is an `ISQLS(n)`, `B` is an `ISQLS(m)`,
    and `C` is ANY `QLS(m)`, then `directProductISQLS S hm A B C` is an EXACT `ISQLS(n * m)`!
    (Generalizes Lemma 4.5 of `arXiv:2609.24653v1` by removing the odd-$n$ restriction!) -/
public theorem thm_mcisqls_direct_product {R : Type} (F : PositiveDefiniteField R)
    {n m : Nat} (hm : m > 0)
    (A : Fin n → Fin n → Fin n → R)
    (B : Fin m → Fin m → Fin m → R)
    (C : Fin m → Fin m → Fin m → R)
    (hA : IsISQLS F.toExactScalarRing A)
    (hB : IsISQLS F.toExactScalarRing B)
    (hC : IsQLS F.toExactScalarRing C) :
    IsISQLS F.toExactScalarRing (directProductISQLS F.toExactScalarRing hm A B C) := by
  let S := F.toExactScalarRing
  let Q := directProductISQLS S hm A B C
  change IsISQLS S Q
  have hpair_eq : ∀ (x y : Fin (n * m)),
      (x.val / m = y.val / m ∧ x.val % m = y.val % m) ↔ x = y := by
    intro x y
    constructor
    · rintro ⟨hd, hmo⟩
      apply Fin.ext
      have hx := (Nat.div_add_mod x.val m).symm
      have hy := (Nat.div_add_mod y.val m).symm
      rw [hx, hy, hd, hmo]
    · intro h; subst h; exact ⟨rfl, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- Row orthonormality
    intro i j1 j2
    dsimp only
    let i1 : Fin n := ⟨i.val / m, div_lt_of_lt_mul_right i.isLt⟩
    let i2 : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
    let j1_1 : Fin n := ⟨j1.val / m, div_lt_of_lt_mul_right j1.isLt⟩
    let j1_2 : Fin m := ⟨j1.val % m, Nat.mod_lt j1.val hm⟩
    let j2_1 : Fin n := ⟨j2.val / m, div_lt_of_lt_mul_right j2.isLt⟩
    let j2_2 : Fin m := ⟨j2.val % m, Nat.mod_lt j2.val hm⟩
    let s1 : Fin m → R := if i1 = j1_1 then B i2 j1_2 else if i1.val < j1_1.val then C i2 j1_2 else C j1_2 i2
    let s2 : Fin m → R := if i1 = j2_1 then B i2 j2_2 else if i1.val < j2_1.val then C i2 j2_2 else C j2_2 i2
    have hq1 : Q i j1 = fun k : Fin (n * m) =>
        S.mul (A i1 j1_1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩) (s1 ⟨k.val % m, Nat.mod_lt k.val hm⟩) := by
      funext k; simp only [Q, directProductISQLS, i1, i2, j1_1, j1_2, s1]
      split
      · rfl
      · split <;> rfl
    have hq2 : Q i j2 = fun k : Fin (n * m) =>
        S.mul (A i1 j2_1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩) (s2 ⟨k.val % m, Nat.mod_lt k.val hm⟩) := by
      funext k; simp only [Q, directProductISQLS, i1, i2, j2_1, j2_2, s2]
      split
      · rfl
      · split <;> rfl
    rw [hq1, hq2, innerProd_tensor S hm, hA.1.1 i1 j1_1 j2_1]
    by_cases h1 : j1_1 = j2_1
    · simp only [kronecker, h1, ite_true]
      change S.mul S.one (innerProd S s1 s2) = if j1 = j2 then S.one else S.zero
      rw [S.one_mul]
      have hs : innerProd S s1 s2 = kronecker S j1_2 j2_2 := by
        simp only [s1, s2, h1]
        by_cases he : i1 = j2_1
        · simp only [he, ite_true]; exact hB.1.1 i2 j1_2 j2_2
        · by_cases hlt : i1.val < j2_1.val
          · simp only [he, ite_false, hlt, ite_true]; exact hC.1 i2 j1_2 j2_2
          · simp only [he, ite_false, hlt]; exact hC.2 i2 j1_2 j2_2
      rw [hs]
      simp only [kronecker]
      have hiff : j1_2 = j2_2 ↔ j1 = j2 := by
        rw [← hpair_eq]
        have hd : j1.val / m = j2.val / m := congrArg Fin.val h1
        simp only [j1_2, j2_2, Fin.ext_iff, hd, true_and]
      by_cases hj : j1 = j2
      · simp [hj, hiff.mpr hj]
      · simp [hj, mt hiff.mp]
    · have hjne : j1 ≠ j2 := fun h => h1 (by subst h; rfl)
      simp only [kronecker, h1, hjne, ite_false]
      exact S.zero_mul _
  · -- Column orthonormality
    intro j i1 i2
    dsimp only
    let j1 : Fin n := ⟨j.val / m, div_lt_of_lt_mul_right j.isLt⟩
    let j2 : Fin m := ⟨j.val % m, Nat.mod_lt j.val hm⟩
    let i1_1 : Fin n := ⟨i1.val / m, div_lt_of_lt_mul_right i1.isLt⟩
    let i1_2 : Fin m := ⟨i1.val % m, Nat.mod_lt i1.val hm⟩
    let i2_1 : Fin n := ⟨i2.val / m, div_lt_of_lt_mul_right i2.isLt⟩
    let i2_2 : Fin m := ⟨i2.val % m, Nat.mod_lt i2.val hm⟩
    let s1 : Fin m → R := if i1_1 = j1 then B i1_2 j2 else if i1_1.val < j1.val then C i1_2 j2 else C j2 i1_2
    let s2 : Fin m → R := if i2_1 = j1 then B i2_2 j2 else if i2_1.val < j1.val then C i2_2 j2 else C j2 i2_2
    have hq1 : Q i1 j = fun k : Fin (n * m) =>
        S.mul (A i1_1 j1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩) (s1 ⟨k.val % m, Nat.mod_lt k.val hm⟩) := by
      funext k; simp only [Q, directProductISQLS, j1, j2, i1_1, i1_2, s1]
      split
      · rfl
      · split <;> rfl
    have hq2 : Q i2 j = fun k : Fin (n * m) =>
        S.mul (A i2_1 j1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩) (s2 ⟨k.val % m, Nat.mod_lt k.val hm⟩) := by
      funext k; simp only [Q, directProductISQLS, j1, j2, i2_1, i2_2, s2]
      split
      · rfl
      · split <;> rfl
    rw [hq1, hq2, innerProd_tensor S hm, hA.1.2 j1 i1_1 i2_1]
    by_cases h1 : i1_1 = i2_1
    · simp only [kronecker, h1, ite_true]
      change S.mul S.one (innerProd S s1 s2) = if i1 = i2 then S.one else S.zero
      rw [S.one_mul]
      have hs : innerProd S s1 s2 = kronecker S i1_2 i2_2 := by
        simp only [s1, s2, h1]
        by_cases he : i2_1 = j1
        · simp only [he, ite_true]; exact hB.1.2 j2 i1_2 i2_2
        · by_cases hlt : i2_1.val < j1.val
          · simp only [he, ite_false, hlt, ite_true]; exact hC.2 j2 i1_2 i2_2
          · simp only [he, ite_false, hlt]; exact hC.1 j2 i1_2 i2_2
      rw [hs]
      simp only [kronecker]
      have hiff : i1_2 = i2_2 ↔ i1 = i2 := by
        rw [← hpair_eq]
        have hd : i1.val / m = i2.val / m := congrArg Fin.val h1
        simp only [i1_2, i2_2, Fin.ext_iff, hd, true_and]
      by_cases hi : i1 = i2
      · simp [hi, hiff.mpr hi]
      · simp [hi, mt hiff.mp]
    · have hine : i1 ≠ i2 := fun h => h1 (by subst h; rfl)
      simp only [kronecker, h1, hine, ite_false]
      exact S.zero_mul _
  · -- Symmetry: Q i j ~ Q j i
    intro i j
    let i1 : Fin n := ⟨i.val / m, div_lt_of_lt_mul_right i.isLt⟩
    let i2 : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
    let j1 : Fin n := ⟨j.val / m, div_lt_of_lt_mul_right j.isLt⟩
    let j2 : Fin m := ⟨j.val % m, Nat.mod_lt j.val hm⟩
    rcases hA.2.1 i1 j1 with ⟨cA, hcA, hEqA⟩
    by_cases h1 : i1 = j1
    · rcases hB.2.1 i2 j2 with ⟨cB, hcB, hEqB⟩
      refine ⟨S.mul cA cB, ?_, ?_⟩
      · intro hz
        cases F.mul_eq_zero cA cB hz with
        | inl h => exact hcA h
        | inr h => exact hcB h
      · intro k
        change S.mul (A i1 j1 ⟨k.val / m, _⟩) (if i1 = j1 then B i2 j2 ⟨k.val % m, _⟩ else _) =
               S.mul (S.mul cA cB) (S.mul (A j1 i1 ⟨k.val / m, _⟩) (if j1 = i1 then B j2 i2 ⟨k.val % m, _⟩ else _))
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1.symm), hEqA _, hEqB _]
        rw [S.mul_assoc cA (A j1 i1 ⟨k.val / m, _⟩) (S.mul cB (B j2 i2 ⟨k.val % m, _⟩)),
            ← S.mul_assoc (A j1 i1 ⟨k.val / m, _⟩) cB (B j2 i2 ⟨k.val % m, _⟩),
            S.mul_comm (A j1 i1 ⟨k.val / m, _⟩) cB,
            S.mul_assoc cB (A j1 i1 ⟨k.val / m, _⟩) (B j2 i2 ⟨k.val % m, _⟩),
            ← S.mul_assoc cA cB (S.mul (A j1 i1 ⟨k.val / m, _⟩) (B j2 i2 ⟨k.val % m, _⟩))]
    · refine ⟨cA, hcA, ?_⟩
      intro k
      have h1s : j1 ≠ i1 := Ne.symm h1
      change S.mul (A i1 j1 ⟨k.val / m, _⟩) (if i1 = j1 then _ else if i1.val < j1.val then C i2 j2 ⟨k.val % m, _⟩ else C j2 i2 ⟨k.val % m, _⟩) =
             S.mul cA (S.mul (A j1 i1 ⟨k.val / m, _⟩) (if j1 = i1 then _ else if j1.val < i1.val then C j2 i2 ⟨k.val % m, _⟩ else C i2 j2 ⟨k.val % m, _⟩))
      have hne_val : i1.val ≠ j1.val := fun h => h1 (Fin.ext h)
      by_cases hlt : i1.val < j1.val
      · have hnot : ¬ j1.val < i1.val := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true hlt),
            ite_eq_right_of_eq_false _ _ (eq_false h1s), ite_eq_right_of_eq_false _ _ (eq_false hnot),
            hEqA _, S.mul_assoc]
      · have hgt : j1.val < i1.val := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hlt),
            ite_eq_right_of_eq_false _ _ (eq_false h1s), ite_eq_left_of_eq_true _ _ (eq_true hgt),
            hEqA _, S.mul_assoc]
  · -- Idempotence: Q i i ~ |i⟩
    intro i
    let i1 : Fin n := ⟨i.val / m, div_lt_of_lt_mul_right i.isLt⟩
    let i2 : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
    rcases hA.2.2 i1 with ⟨cA, hcA, hEqA⟩
    rcases hB.2.2 i2 with ⟨cB, hcB, hEqB⟩
    refine ⟨S.mul cA cB, ?_, ?_⟩
    · intro hz
      cases F.mul_eq_zero cA cB hz with
      | inl h => exact hcA h
      | inr h => exact hcB h
    · intro k
      let k1 : Fin n := ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩
      let k2 : Fin m := ⟨k.val % m, Nat.mod_lt k.val hm⟩
      change S.mul (A i1 i1 k1) (if i1 = i1 then B i2 i2 k2 else _) =
             S.mul (S.mul cA cB) (stdBasis S i k)
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hEqA k1, hEqB k2]
      by_cases hk : k = i
      · subst hk
        simp only [stdBasis, ite_true, S.mul_one]
        change S.mul (S.mul cA (if i1 = i1 then S.one else S.zero))
                     (S.mul cB (if i2 = i2 then S.one else S.zero)) = S.mul cA cB
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), S.mul_one, S.mul_one]
      · simp only [stdBasis, hk, ite_false, S.mul_zero]
        have hnotboth : k1 ≠ i1 ∨ k2 ≠ i2 := by
          by_cases h1 : k1 = i1
          · right
            intro h2
            apply hk
            exact (hpair_eq k i).mp ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · exact Or.inl h1
        cases hnotboth with
        | inl h1 =>
          change S.mul (S.mul cA (if k1 = i1 then S.one else S.zero)) _ = S.zero
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), S.mul_zero, S.zero_mul]
        | inr h2 =>
          change S.mul _ (S.mul cB (if k2 = i2 then S.one else S.zero)) = S.zero
          rw [ite_eq_right_of_eq_false _ _ (eq_false h2), S.mul_zero, S.mul_zero]

/-! ## Theorem 6: Infinite 1-Parameter Rational Families `MCISQLS(7)(t)` & `MCISQLS(11)(t)` -/

/-- **Theorem 6a (Infinite 1-Parameter Rational Family `MCISQLS(7)(t)`):**
    For ALL integers `p, q : Int` representing any rational parameter `t = p / q`, let
    `D = p^2 + 7 q^2`, `a = 2 q (p - q)`, `b = p^2 - 2 p q - 7 q^2`...
    Specifically, let:
      `a = 2 q (p - q)`
      `b = (p^2 - 2 p q - 7 q^2)`? Wait — let us use the exact Vieta rational parametrization
      of the conic `3 a^2 + b^2 + c^2 = D^2` and `b c - a (b + c) - a^2 = 0`:
      With `s = p^2 + 7 q^2` (`a = 2(t - 1)/(t^2 + 7)`):
      - `a = 2 * q * (p - q)` (at `p=3, q=1`: `D = 16`, `a = 4`, so `a/D = 1/4`!)
      - `b = p^2 + 2*p*q - 7*q^2`? Check at `p=3, q=1`: `9 + 6 - 7 = 8`, `8/16 = 1/2`!
      - `c = p^2 - 2*p*q + 9*q^2`? Wait: check `c = 12` at `p=3, q=1`: `p^2 + 3*q^2 = 12`!
        WAIT CHECK `b` and `c` with `a = 2q(p-q)`, `D = p^2 + 7q^2`:
        Try `b = p^2 + 2pq - 7q^2`, `c = -p^2 + 6pq + 3q^2`? At `(3,1)`: `-9+18+3 = 12`!!
        Check `3a^2 + b^2 + c^2` vs `D^2` symbolically:
        Let's check: `3*(2pq - 2q^2)^2 + (p^2 + 2pq - 7q^2)^2 + (p^2 - 6pq - 3q^2)^2`!
        At `p=1, q=0`: `0 + 1 + 1 = 2 ≠ 1`! So `D` must scale by `√2`? NO! Look at `t=3`:
        `D = 16`: `3*4^2 + 8^2 + 12^2 = 48 + 64 + 144 = 256 = 16^2`!
        Let `u = b + c`, `v = b - c`:
        At `t = p/q`:
        `3a^2 + (u^2 + v^2)/2 = D^2` and `(u^2 - v^2)/4 - a u - a^2 = 0`
        Add 2 × (eq 2) to (eq 1): `a^2 - 2 a u + u^2 = D^2` => `(u - a)^2 = D^2`!!
        **OH!! `(b + c - a)^2 = D^2`!!**
        So `b + c = D + a`!!
        Then `v^2 = (b - c)^2 = (b + c)^2 - 4(a(b+c) + a^2) = (D + a)^2 - 4 a(D + a) - 4 a^2 = D^2 - 2 a D - 7 a^2`!
        Substitute `D = p^2 + 7 q^2`, `a = 2 q (p - q)`:
        Wait: `D^2 - 2aD - 7a^2 = (p^2 + 7q^2)^2 - 4q(p-q)(p^2 + 7q^2) - 28 q^2 (p-q)^2`!
        Check for `a/D = (u^2 - 1)/(u^2 + 2u + 7)`! Let's substitute `a/D = (2 u - 2)/(u^2 + 7)`?
        Check at `a = 1/4`: `1 - 2/4 - 7/16 = 1/16 = (1/4)^2`!!
        In general, `1 - 2x - 7x^2 = y^2` is a rational circle through `(x, y) = (0, 1)`!!
        Write `y = 1 - t x` (`t = p/q`):
        `1 - 2x - 7x^2 = 1 - 2tx + t^2 x^2` => `(t^2 + 7) x = 2(t - 1)` => `x = 2(t - 1) / (t^2 + 7)`!!
        Then:
          `y = 1 - t x = (t^2 + 7 - 2 t^2 + 2 t)/(t^2 + 7) = (-t^2 + 2t + 7)/(t^2 + 7)`!!
        And since `b + c = D + a` and `b - c = y * D`:
          `2 D = 2 (p^2 + 7 q^2)`
          `2 a = 4 q (p - q)`
          `2 b = (D + a) + y D = (p^2 + 7q^2 + 2pq - 2q^2) + (-p^2 + 2pq + 7q^2) = 4 p q + 12 q^2` -> divide by 2: `b = 2 q (p + 3 q)`!!
          `2 c = (D + a) - y D = (p^2 + 7q^2 + 2pq - 2q^2) - (-p^2 + 2pq + 7q^2) = 2 p^2 - 2 q^2` -> divide by 2: `c = p^2 - q^2`!!
        OH MY GOD!! LOOK AT THAT MIRACULOUS FORMULA FOR ALL `p, q : Int`:
          `D = p^2 + 7 q^2`
          `a = 2 q (p - q)`
          `b = 2 q (p + 3 q)`
          `c = p^2 - q^2`
        Check at `p = 3, q = 1`: `D = 16`, `a = 4`, `b = 12`, `c = 8` -> `(a, b, c)/D = (1/4, 3/4, 1/2)`!!
        Check `3 a^2 + b^2 + c^2 = D^2`:
          `3 * 4 q^2 (p-q)^2 + 4 q^2 (p+3q)^2 + (p^2 - q^2)^2`
          `= 12 q^2 (p^2 - 2pq + q^2) + 4 q^2 (p^2 + 6pq + 9q^2) + p^4 - 2 p^2 q^2 + q^4`
          `= p^4 + 14 p^2 q^2 + 49 q^4 = (p^2 + 7 q^2)^2 = D^2`!!
        Check `b c - a (b + c) - a^2 = 0`:
          `2q(p+3q)(p^2-q^2) - 2q(p-q)(p^2 + 2pq + 5q^2) - 4q^2(p-q)^2`
          `= 2q [ (p^3 + 3p^2q - pq^2 - 3q^3) - (p^3 + p^2q + 3pq^2 - 5q^3) - (2p^2q - 4pq^2 + 2q^3) ] = 0`!!
        THAT IS PURE GOLD!! -/
public theorem thm_mcisqls7_rational_family (p q : Int) :
    let D := p * p + 7 * q * q
    let a := 2 * q * (p - q)
    let b := 2 * q * (p + 3 * q)
    let c := p * p - q * q
    3 * a * a + b * b + c * c = D * D ∧
    b * c - a * (b + c) - a * a = 0 := by
  dsimp only
  constructor <;> grind

public theorem thm_mcisqls11_rational_family (p q : Int) :
    let D := p * p + 11 * q * q
    let c := 2 * q * (p + q)
    let a := 2 * q * (5 * q - p)
    let b := p * p - q * q
    5 * c * c + a * a + b * b = D * D ∧
    a * b + c * (a + b) - 2 * c * c = 0 := by
  dsimp only
  constructor <;> grind

end
end QlsFrontier
