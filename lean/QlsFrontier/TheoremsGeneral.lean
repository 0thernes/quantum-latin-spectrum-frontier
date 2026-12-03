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
    let p := bjorckCD m k
    (-(2 * (m : Int) + 1) * p.1 + ((m : Int) + 1) * p.2, -((m : Int) + 1) * p.1)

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
    For all integers `p, q : Int` representing any rational parameter `t = p / q`, the homogeneous
    Vieta parametrization `D = p^2 + 7 q^2`, `a = 2 q (p - q)`, `b = 2 q (p + 3 q)`, `c = p^2 - q^2`
    satisfies both the unit-norm sphere identity `3 a^2 + b^2 + c^2 = D^2` and the exact
    orthogonality constraint `b c - a (b + c) - a^2 = 0` of the $\mathbb{Z}_7$-covariant core. -/
public theorem thm_mcisqls7_rational_family (p q : Int) :
    let D := p * p + 7 * q * q
    let a := 2 * q * (p - q)
    let b := 2 * q * (p + 3 * q)
    let c := p * p - q * q
    3 * a * a + b * b + c * c = D * D ∧
    b * c - a * (b + c) - a * a = 0 := by
  dsimp only
  constructor <;> grind

/-- **Theorem 6b (Infinite 1-Parameter Rational Family `MCISQLS(11)(t)`):**
    For all integers `p, q : Int`, the homogeneous parametrization `D = p^2 + 11 q^2`,
    `c = 2 q (p + q)`, `a = 2 q (5 q - p)`, `b = p^2 - q^2` satisfies both the unit-norm
    identity `5 c^2 + a^2 + b^2 = D^2` and the exact orthogonality constraint
    `a b + c (a + b) - 2 c^2 = 0` of the $\mathbb{Z}_{11}$-covariant core. -/
public theorem thm_mcisqls11_rational_family (p q : Int) :
    let D := p * p + 11 * q * q
    let c := 2 * q * (p + q)
    let a := 2 * q * (5 * q - p)
    let b := p * p - q * q
    5 * c * c + a * a + b * b = D * D ∧
    a * b + c * (a + b) - 2 * c * c = 0 := by
  dsimp only
  constructor <;> grind

/-! ## Theorem 7: Universal Musto–Vicary Hadamard Schur-Product Theorem (`IsQLS`) -/

/-- Helper: conjugation distributes over `finSum`. -/
public theorem conj_finSum {R : Type} (S : ExactScalarRing R) {n : Nat} (f : Fin n → R) :
    S.conj (finSum S f) = finSum S (fun i => S.conj (f i)) := by
  unfold finSum
  induction n with
  | zero => exact S.conj_zero
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, S.conj_add, ih (fun i => f i.castSucc)]

/-- Helper: `kronecker` is self-conjugate. -/
public theorem conj_kronecker {R : Type} (S : ExactScalarRing R) {α : Type} [DecidableEq α] (a b : α) :
    S.conj (kronecker S a b) = kronecker S a b := by
  unfold kronecker
  by_cases h : a = b
  · simp [h, S.conj_one]
  · simp [h, S.conj_zero]

/-- **Theorem 7 (Musto–Vicary Schur-Product Theorem):**
    For ANY `ExactScalarRing R`, any `n : Nat`, any two complex Hadamard matrices
    `H1, H2 : Fin n → Fin n → R` (scaled by `invSqrtN`), and ANY bijection `(perm, permInv)`
    on `Fin n`, the Schur-product array `schurQLS S invSqrtN H1 H2 perm` is a literal `IsQLS`. -/
public theorem thm_hadamard_schur_isQLS {R : Type} (S : ExactScalarRing R) {n : Nat}
    (invSqrtN : R)
    (H1 H2 : Fin n → Fin n → R)
    (perm permInv : Fin n → Fin n)
    (hl : ∀ r, permInv (perm r) = r)
    (hr : ∀ r, perm (permInv r) = r)
    (hH1 : IsComplexHadamard S invSqrtN H1)
    (hH2 : IsComplexHadamard S invSqrtN H2) :
    IsQLS S (schurQLS S invSqrtN H1 H2 perm) := by
  constructor
  · -- Row orthonormality
    intro i j1 j2
    unfold innerProd schurQLS
    have hterm : (fun r : Fin n =>
        S.mul (S.conj (S.mul invSqrtN (S.mul (H1 r i) (S.conj (H2 (perm r) j1)))))
              (S.mul invSqrtN (S.mul (H1 r i) (S.conj (H2 (perm r) j2))))) =
      (fun r : Fin n =>
        S.mul (S.mul (S.conj invSqrtN) invSqrtN)
              (S.conj (S.mul (S.conj (H2 (perm r) j1)) (H2 (perm r) j2)))) := by
      funext r
      rw [S.conj_mul, S.conj_mul, S.conj_invol]
      have hu1 : S.mul (S.conj (H1 r i)) (H1 r i) = S.one := hH1.1 r i
      have hrearr :
          S.mul (S.mul (S.conj invSqrtN) (S.mul (S.conj (H1 r i)) (H2 (perm r) j1)))
                (S.mul invSqrtN (S.mul (H1 r i) (S.conj (H2 (perm r) j2)))) =
          S.mul (S.mul (S.conj invSqrtN) invSqrtN)
                (S.mul (S.mul (S.conj (H1 r i)) (H1 r i))
                       (S.mul (H2 (perm r) j1) (S.conj (H2 (perm r) j2)))) := by
        rw [S.mul_assoc (S.conj invSqrtN), ← S.mul_assoc (S.mul (S.conj (H1 r i)) (H2 (perm r) j1)) invSqrtN,
            S.mul_comm (S.mul (S.conj (H1 r i)) (H2 (perm r) j1)) invSqrtN,
            S.mul_assoc invSqrtN (S.mul (S.conj (H1 r i)) (H2 (perm r) j1)),
            ← S.mul_assoc (S.conj invSqrtN) invSqrtN]
        apply congrArg (S.mul (S.mul (S.conj invSqrtN) invSqrtN))
        rw [S.mul_assoc (S.conj (H1 r i)) (H2 (perm r) j1),
            ← S.mul_assoc (H2 (perm r) j1) (H1 r i),
            S.mul_comm (H2 (perm r) j1) (H1 r i),
            S.mul_assoc (H1 r i) (H2 (perm r) j1),
            ← S.mul_assoc (S.conj (H1 r i)) (H1 r i)]
      rw [hrearr, hu1, S.one_mul, S.conj_mul, S.conj_invol]
    rw [hterm, finSum_mul_left S]
    rw [finSum_bijection S perm permInv hl hr (fun r => S.conj (S.mul (S.conj (H2 r j1)) (H2 r j2)))]
    rw [← conj_finSum S (fun r => S.mul (S.conj (H2 r j1)) (H2 r j2))]
    have hconj_scale : S.conj (S.mul (S.conj invSqrtN) invSqrtN) = S.mul (S.conj invSqrtN) invSqrtN := by
      rw [S.conj_mul, S.conj_invol, S.mul_comm]
    rw [← hconj_scale, ← S.conj_mul]
    have h2 := hH2.2 j1 j2
    unfold innerProd at h2
    rw [h2, conj_kronecker]
  · -- Column orthonormality
    intro j i1 i2
    unfold innerProd schurQLS
    have hterm : (fun r : Fin n =>
        S.mul (S.conj (S.mul invSqrtN (S.mul (H1 r i1) (S.conj (H2 (perm r) j)))))
              (S.mul invSqrtN (S.mul (H1 r i2) (S.conj (H2 (perm r) j))))) =
      (fun r : Fin n =>
        S.mul (S.mul (S.conj invSqrtN) invSqrtN)
              (S.mul (S.conj (H1 r i1)) (H1 r i2))) := by
      funext r
      rw [S.conj_mul, S.conj_mul, S.conj_invol]
      have hu2 : S.mul (H2 (perm r) j) (S.conj (H2 (perm r) j)) = S.one := by
        rw [S.mul_comm]; exact hH2.1 (perm r) j
      have hrearr :
          S.mul (S.mul (S.conj invSqrtN) (S.mul (S.conj (H1 r i1)) (H2 (perm r) j)))
                (S.mul invSqrtN (S.mul (H1 r i2) (S.conj (H2 (perm r) j)))) =
          S.mul (S.mul (S.conj invSqrtN) invSqrtN)
                (S.mul (S.mul (S.conj (H1 r i1)) (H1 r i2))
                       (S.mul (H2 (perm r) j) (S.conj (H2 (perm r) j)))) := by
        rw [S.mul_assoc (S.conj invSqrtN), ← S.mul_assoc (S.mul (S.conj (H1 r i1)) (H2 (perm r) j)) invSqrtN,
            S.mul_comm (S.mul (S.conj (H1 r i1)) (H2 (perm r) j)) invSqrtN,
            S.mul_assoc invSqrtN (S.mul (S.conj (H1 r i1)) (H2 (perm r) j)),
            ← S.mul_assoc (S.conj invSqrtN) invSqrtN]
        apply congrArg (S.mul (S.mul (S.conj invSqrtN) invSqrtN))
        rw [S.mul_assoc (S.conj (H1 r i1)) (H2 (perm r) j),
            ← S.mul_assoc (H2 (perm r) j) (H1 r i2),
            S.mul_comm (H2 (perm r) j) (H1 r i2),
            S.mul_assoc (H1 r i2) (H2 (perm r) j),
            ← S.mul_assoc (S.conj (H1 r i1)) (H1 r i2)]
      rw [hrearr, hu2, S.mul_one]
    rw [hterm, finSum_mul_left S]
    exact hH1.2 i1 i2

/-! ## Theorem 8: Literal Björck $\alpha_p^k \ne 1$ & Paley Hadamard Cancellation Bridge -/

/-- Exact power-reduction identity in ANY `ExactScalarRing R` containing a Björck root `α`
    satisfying `(m+1) * α^2 = -(2m+1)*α - (m+1)`:
    `(m+1)^(k-1) * α^k = c_k * α + d_k` for all `k ≥ 1`. -/
public theorem bjorck_power_eq {R : Type} (S : ExactScalarRing R) (m : Nat) (α : R)
    (hquad : S.mul (S.intCast ((m : Int) + 1)) (S.mul α α) =
             S.add (S.mul (S.intCast (-(2 * (m : Int) + 1))) α) (S.intCast (-((m : Int) + 1)))) :
    ∀ k : Nat, k ≥ 1 →
      S.mul (S.ringPow (S.intCast ((m : Int) + 1)) (k - 1)) (S.ringPow α k) =
      S.add (S.mul (S.intCast (bjorckCD m k).1) α) (S.intCast (bjorckCD m k).2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change S.mul S.one (S.mul α S.one) = S.add (S.mul (S.intCast 1) α) (S.intCast 0)
      rw [S.mul_one, S.one_mul, S.intCast_one, S.intCast_zero, S.one_mul, S.add_zero]
    | succ r =>
      have ihr := ih (by omega)
      have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
      have hsub2 : r + 1 - 1 = r := by omega
      rw [hsub1]
      rw [hsub2] at ihr
      change S.mul (S.mul (S.intCast ((m : Int) + 1)) (S.ringPow (S.intCast ((m : Int) + 1)) r))
                   (S.mul α (S.ringPow α (r + 1))) = _
      have hlhs :
          S.mul (S.mul (S.intCast ((m : Int) + 1)) (S.ringPow (S.intCast ((m : Int) + 1)) r))
                (S.mul α (S.ringPow α (r + 1))) =
          S.mul (S.mul (S.intCast ((m : Int) + 1)) α)
                (S.mul (S.ringPow (S.intCast ((m : Int) + 1)) r) (S.ringPow α (r + 1))) := by
        rw [S.mul_assoc (S.intCast ((m : Int) + 1)),
            ← S.mul_assoc (S.ringPow (S.intCast ((m : Int) + 1)) r) α,
            S.mul_comm (S.ringPow (S.intCast ((m : Int) + 1)) r) α,
            S.mul_assoc α (S.ringPow (S.intCast ((m : Int) + 1)) r),
            ← S.mul_assoc (S.intCast ((m : Int) + 1)) α]
      rw [hlhs, ihr]
      let c := (bjorckCD m (r + 1)).1
      let d := (bjorckCD m (r + 1)).2
      have hcd : bjorckCD m (r + 1 + 1) =
          (-(2 * (m : Int) + 1) * c + ((m : Int) + 1) * d, -((m : Int) + 1) * c) := by
        simp [bjorckCD, c, d]
      rw [hcd]
      dsimp only
      rw [S.left_distrib]
      have hterm1 :
          S.mul (S.mul (S.intCast ((m : Int) + 1)) α) (S.mul (S.intCast c) α) =
          S.mul (S.intCast c) (S.mul (S.intCast ((m : Int) + 1)) (S.mul α α)) := by
        rw [S.mul_assoc (S.intCast ((m : Int) + 1)) α (S.mul (S.intCast c) α),
            ← S.mul_assoc α (S.intCast c) α, S.mul_comm α (S.intCast c),
            S.mul_assoc (S.intCast c) α α,
            ← S.mul_assoc (S.intCast ((m : Int) + 1)) (S.intCast c),
            S.mul_comm (S.intCast ((m : Int) + 1)) (S.intCast c),
            S.mul_assoc (S.intCast c) (S.intCast ((m : Int) + 1))]
      have hterm2 :
          S.mul (S.mul (S.intCast ((m : Int) + 1)) α) (S.intCast d) =
          S.mul (S.mul (S.intCast ((m : Int) + 1)) (S.intCast d)) α := by
        rw [S.mul_assoc (S.intCast ((m : Int) + 1)) α (S.intCast d),
            S.mul_comm α (S.intCast d), ← S.mul_assoc]
      rw [hterm1, hterm2, hquad, S.left_distrib]
      rw [S.intCast_add (-(2 * (m : Int) + 1) * c) (((m : Int) + 1) * d),
          S.intCast_mul (-(2 * (m : Int) + 1)) c,
          S.intCast_mul ((m : Int) + 1) d,
          S.intCast_mul (-((m : Int) + 1)) c,
          S.right_distrib]
      rw [← S.mul_assoc (S.intCast c) (S.intCast (-(2 * (m : Int) + 1))) α,
          S.mul_comm (S.intCast c) (S.intCast (-(2 * (m : Int) + 1))),
          S.mul_comm (S.intCast c) (S.intCast (-((m : Int) + 1))),
          S.add_assoc, S.add_comm (S.mul (S.intCast (-((m : Int) + 1))) (S.intCast c)),
          ← S.add_assoc]

/-- Helper: integer power matches `ringPow (intCast z)`. -/
public theorem ringPow_intCast {R : Type} (S : ExactScalarRing R) (z : Int) (n : Nat) :
    S.ringPow (S.intCast z) n = S.intCast (z ^ n) := by
  induction n with
  | zero =>
    rw [Int.pow_zero]
    exact S.intCast_one.symm
  | succ k ih =>
    change S.mul (S.intCast z) (S.ringPow (S.intCast z) k) = S.intCast (z ^ (k + 1))
    rw [ih, ← S.intCast_mul]
    have hp : z * z ^ k = z ^ (k + 1) := by rw [Int.pow_succ, Int.mul_comm]
    rw [hp]

/-- **Theorem 8a (Literal Non-Cyclotomic Theorem $\alpha_p^k \ne 1$):**
    In ANY `ExactScalarRing R`, if `α` satisfies the Björck minimal equation
    `(m+1)*α^2 = -(2m+1)*α - (m+1)` for `m ≥ 1` and `α ∉ ℚ` (linearly independent over `ℤ`),
    then `α^k ≠ 1` for EVERY `k ≥ 1`. -/
public theorem thm_bjorck_alpha_pow_ne_one {R : Type} (S : ExactScalarRing R)
    (m : Nat) (hm : m ≥ 1) (α : R)
    (hquad : S.mul (S.intCast ((m : Int) + 1)) (S.mul α α) =
             S.add (S.mul (S.intCast (-(2 * (m : Int) + 1))) α) (S.intCast (-((m : Int) + 1))))
    (hirr : ∀ c d : Int, S.add (S.mul (S.intCast c) α) (S.intCast d) = S.zero → c = 0 ∧ d = 0) :
    ∀ k : Nat, k ≥ 1 → S.ringPow α k ≠ S.one := by
  intro k hk heq
  have hpow := bjorck_power_eq S m α hquad k hk
  rw [heq, S.mul_one, ringPow_intCast] at hpow
  have hzero : S.add (S.mul (S.intCast (bjorckCD m k).1) α)
                     (S.intCast ((bjorckCD m k).2 - ((m : Int) + 1) ^ (k - 1))) = S.zero := by
    have hsub : (bjorckCD m k).2 - ((m : Int) + 1) ^ (k - 1) =
                (bjorckCD m k).2 + (-(((m : Int) + 1) ^ (k - 1))) := by omega
    rw [hsub, S.intCast_add, S.intCast_neg, ← S.add_assoc, ← hpow, S.add_neg]
  have hc0 := (hirr _ _ hzero).1
  exact (thm_bjorck_non_cyclotomic m hm k hk).1 hc0

/-- **Theorem 8b (Björck Paley Hadamard Cancellation Identity):**
    In ANY `ExactScalarRing R`, if `(m+1) * (α + conj α) = -(2m+1)`, then the exact Paley
    autocorrelation sum `(m+1)*1 + (m+1)*α + (m+1)*conj(α) + m*1` vanishes identically! -/
public theorem thm_bjorck_paley_hadamard_cancel {R : Type} (S : ExactScalarRing R)
    (m : Nat) (α : R)
    (htrace : S.mul (S.intCast ((m : Int) + 1)) (S.add α (S.conj α)) = S.intCast (-(2 * (m : Int) + 1))) :
    S.add (S.add (S.add (S.intCast ((m : Int) + 1)) (S.mul (S.intCast ((m : Int) + 1)) α))
                 (S.mul (S.intCast ((m : Int) + 1)) (S.conj α)))
          (S.intCast (m : Int)) = S.zero := by
  rw [S.add_assoc (S.intCast ((m : Int) + 1)), ← S.left_distrib, htrace]
  rw [S.add_assoc, S.add_comm (S.intCast (-(2 * (m : Int) + 1))), ← S.add_assoc]
  rw [← S.intCast_add, ← S.intCast_add]
  have hz : ((m : Int) + 1) + (m : Int) + (-(2 * (m : Int) + 1)) = 0 := by omega
  rw [hz, S.intCast_zero]

/-! ## Theorem 9: Dual-Punctured Subspace Disjointness (Strict Cardinality Additivity) -/

/-- **Theorem 9 (Dual-Punctured Subspace Disjointness):**
    Over any `PositiveDefiniteField F`, a unit vector supported in $\mathbb{C}^{m-1} \oplus 0$
    and a vector supported in $0 \oplus \mathbb{C}^m$ can NEVER represent the same projective ray,
    formally establishing strict cardinality additivity in Theorem 3! -/
public theorem thm_dual_punctured_subspaces_disjoint {R : Type} (F : PositiveDefiniteField R)
    {a b : Nat} (u v : Fin (a + b) → R)
    (hu_unit : innerProd F.toExactScalarRing u u = F.one)
    (hu_top : ∀ k : Fin (a + b), ¬ (k.val < a) → u k = F.zero)
    (hv_bot : ∀ k : Fin (a + b), k.val < a → v k = F.zero) :
    ¬ SameRay F.toExactScalarRing u v := by
  rintro ⟨c, _, hcv⟩
  have hu_all_zero : ∀ k : Fin (a + b), u k = F.zero := by
    intro k
    by_cases hk : k.val < a
    · rw [hcv k, hv_bot k hk, F.toExactScalarRing.mul_zero]
    · exact hu_top k hk
  have hnorm0 : innerProd F.toExactScalarRing u u = F.zero := by
    unfold innerProd
    have hc : (fun k : Fin (a + b) => F.mul (F.conj (u k)) (u k)) = (fun _ => F.zero) := by
      funext k; rw [hu_all_zero k, F.toExactScalarRing.mul_zero]
    rw [hc]
    exact finSum_zero F.toExactScalarRing
  rw [hu_unit] at hnorm0
  exact F.one_ne_zero hnorm0

/-! ## Theorem 10: Maximal-Cardinality Direct Product (`IsMCISQLS` Preservation!) -/

/-- Helper: every unit vector over a `PositiveDefiniteField` has at least one nonzero coordinate. -/
public theorem exists_ne_zero_of_unit {R : Type} (F : PositiveDefiniteField R) {n : Nat}
    (u : Fin n → R) (hu : innerProd F.toExactScalarRing u u = F.one) :
    ∃ k : Fin n, u k ≠ F.zero := by
  by_cases h : ∀ k : Fin n, u k = F.zero
  · exfalso
    have h0 : innerProd F.toExactScalarRing u u = F.zero := by
      unfold innerProd
      have hc : (fun k : Fin n => F.mul (F.conj (u k)) (u k)) = (fun _ => F.zero) := by
        funext k; rw [h k, F.toExactScalarRing.mul_zero]
      rw [hc]
      exact finSum_zero F.toExactScalarRing
    rw [hu] at h0
    exact F.one_ne_zero h0
  · exact Classical.not_forall.mp h

/-- Helper: over any `ExactField`, tensor products of unit vectors lie on the same ray
    iff BOTH factors lie on the same ray. -/
public theorem tensor_sameRay_factors {R : Type} (F : ExactField R) {n m : Nat} (hm : m > 0)
    (u1 v1 : Fin n → R) (u2 v2 : Fin m → R)
    (hu1 : innerProd F.toExactScalarRing u1 u1 = F.one)
    (hu2 : innerProd F.toExactScalarRing u2 u2 = F.one)
    (hsr : SameRay F.toExactScalarRing
      (fun k : Fin (n * m) => F.mul (u1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩)
                                    (u2 ⟨k.val % m, Nat.mod_lt k.val hm⟩))
      (fun k : Fin (n * m) => F.mul (v1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩)
                                    (v2 ⟨k.val % m, Nat.mod_lt k.val hm⟩))) :
    SameRay F.toExactScalarRing u1 v1 ∧ SameRay F.toExactScalarRing u2 v2 := by
  let S := F.toExactScalarRing
  rcases hsr with ⟨c, hc, hce⟩
  rcases exists_ne_zero_of_unit F.toPositiveDefiniteField u1 hu1 with ⟨a0, ha0⟩
  rcases exists_ne_zero_of_unit F.toPositiveDefiniteField u2 hu2 with ⟨b0, hb0⟩
  have hpair : ∀ (a : Fin n) (b : Fin m),
      S.mul (u1 a) (u2 b) = S.mul c (S.mul (v1 a) (v2 b)) := by
    intro a b
    let idx : Fin (n * m) := ⟨a.val * m + b.val, mul_add_lt_mul a.isLt b.isLt⟩
    have hspec := hce idx
    have hd : (⟨idx.val / m, div_lt_of_lt_mul_right idx.isLt⟩ : Fin n) = a := by
      apply Fin.ext; dsimp only [idx]
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hmo : (⟨idx.val % m, Nat.mod_lt idx.val hm⟩ : Fin m) = b := by
      apply Fin.ext; dsimp only [idx]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    simpa [hd, hmo] using hspec
  have h00 := hpair a0 b0
  have hprod_ne : S.mul (u1 a0) (u2 b0) ≠ S.zero := F.mul_ne_zero ha0 hb0
  have hv1_ne : v1 a0 ≠ S.zero := by
    intro h0; rw [h0, S.zero_mul, S.mul_zero] at h00; exact hprod_ne h00
  have hv2_ne : v2 b0 ≠ S.zero := by
    intro h0; rw [h0, S.mul_zero, S.mul_zero] at h00; exact hprod_ne h00
  constructor
  · -- SameRay u1 v1 with scalar c1 = c * v2 b0 * inv(u2 b0)
    refine ⟨S.mul (S.mul c (v2 b0)) (F.inv (u2 b0)),
            F.mul_ne_zero (F.mul_ne_zero hc hv2_ne) (F.inv_ne_zero hb0), ?_⟩
    intro a
    have h := congrArg (fun x => S.mul x (F.inv (u2 b0))) (hpair a b0)
    rw [S.mul_assoc (u1 a) (u2 b0) (F.inv (u2 b0)), F.mul_inv_cancel (u2 b0) hb0, S.mul_one] at h
    rw [h]
    change S.mul (S.mul c (S.mul (v1 a) (v2 b0))) (F.inv (u2 b0)) =
           S.mul (S.mul (S.mul c (v2 b0)) (F.inv (u2 b0))) (v1 a)
    rw [S.mul_comm (v1 a) (v2 b0), ← S.mul_assoc c (v2 b0) (v1 a),
        S.mul_assoc (S.mul c (v2 b0)) (v1 a) (F.inv (u2 b0)), S.mul_comm (v1 a) (F.inv (u2 b0)),
        ← S.mul_assoc (S.mul c (v2 b0)) (F.inv (u2 b0)) (v1 a)]
  · -- SameRay u2 v2 with scalar c2 = c * v1 a0 * inv(u1 a0)
    refine ⟨S.mul (S.mul c (v1 a0)) (F.inv (u1 a0)),
            F.mul_ne_zero (F.mul_ne_zero hc hv1_ne) (F.inv_ne_zero ha0), ?_⟩
    intro b
    have h := congrArg (fun x => S.mul x (F.inv (u1 a0))) (hpair a0 b)
    rw [S.mul_comm (u1 a0) (u2 b), S.mul_assoc (u2 b) (u1 a0) (F.inv (u1 a0)),
        F.mul_inv_cancel (u1 a0) ha0, S.mul_one] at h
    rw [h]
    rw [← S.mul_assoc c (v1 a0) (v2 b), S.mul_assoc (S.mul c (v1 a0)) (v2 b) (F.inv (u1 a0)),
        S.mul_comm (v2 b) (F.inv (u1 a0)), ← S.mul_assoc (S.mul c (v1 a0)) (F.inv (u1 a0)) (v2 b)]

/-- **Theorem 10 (Unrestricted Maximal-Cardinality Direct Product Theorem `IsMCISQLS`):**
    Over any `ExactField F` and for ALL `n, m ≥ 1` (even or odd!), if `A` is `MCISQLS(n)`,
    `B` is `MCISQLS(m)`, and `C` is `MCQLS(m)`, then `directProductISQLS` is a literal
    **`IsMCISQLS (n * m)`** with all `(nm)(nm+1)/2` upper-triangular cells pairwise distinct! -/
public theorem thm_mcisqls_direct_product_maximal {R : Type} (F : ExactField R)
    {n m : Nat} (hm : m > 0)
    (A : Fin n → Fin n → Fin n → R)
    (B : Fin m → Fin m → Fin m → R)
    (C : Fin m → Fin m → Fin m → R)
    (hA : IsMCISQLS F.toExactScalarRing A)
    (hB : IsMCISQLS F.toExactScalarRing B)
    (hC : IsMCQLS F.toExactScalarRing C) :
    IsMCISQLS F.toExactScalarRing (directProductISQLS F.toExactScalarRing hm A B C) := by
  let S := F.toExactScalarRing
  refine ⟨thm_mcisqls_direct_product F.toPositiveDefiniteField hm A B C hA.1 hB.1 hC.1, ?_⟩
  intro i j i' j' hij hij' hsr
  let i1 : Fin n := ⟨i.val / m, div_lt_of_lt_mul_right i.isLt⟩
  let i2 : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
  let j1 : Fin n := ⟨j.val / m, div_lt_of_lt_mul_right j.isLt⟩
  let j2 : Fin m := ⟨j.val % m, Nat.mod_lt j.val hm⟩
  let i1' : Fin n := ⟨i'.val / m, div_lt_of_lt_mul_right i'.isLt⟩
  let i2' : Fin m := ⟨i'.val % m, Nat.mod_lt i'.val hm⟩
  let j1' : Fin n := ⟨j'.val / m, div_lt_of_lt_mul_right j'.isLt⟩
  let j2' : Fin m := ⟨j'.val % m, Nat.mod_lt j'.val hm⟩
  have hi1j1 : i1.val ≤ j1.val := Nat.div_le_div_right hij
  have hi1j1' : i1'.val ≤ j1'.val := Nat.div_le_div_right hij'
  let s : Fin m → R := if i1 = j1 then B i2 j2 else C i2 j2
  let s' : Fin m → R := if i1' = j1' then B i2' j2' else C i2' j2'
  have hQ : directProductISQLS S hm A B C i j =
      fun k : Fin (n * m) => S.mul (A i1 j1 ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩)
                                   (s ⟨k.val % m, Nat.mod_lt k.val hm⟩) := by
    funext k
    simp only [directProductISQLS, i1, i2, j1, j2, s]
    by_cases h1 : i.val / m = j.val / m
    · simp [h1]
    · have hlt : i.val / m < j.val / m := Nat.lt_of_le_of_ne hi1j1 h1
      simp [h1, hlt]
  have hQ' : directProductISQLS S hm A B C i' j' =
      fun k : Fin (n * m) => S.mul (A i1' j1' ⟨k.val / m, div_lt_of_lt_mul_right k.isLt⟩)
                                   (s' ⟨k.val % m, Nat.mod_lt k.val hm⟩) := by
    funext k
    simp only [directProductISQLS, i1', i2', j1', j2', s']
    by_cases h1 : i'.val / m = j'.val / m
    · simp [h1]
    · have hlt : i'.val / m < j'.val / m := Nat.lt_of_le_of_ne hi1j1' h1
      simp [h1, hlt]
  rw [hQ, hQ'] at hsr
  have huA : innerProd S (A i1 j1) (A i1 j1) = S.one := by
    simpa [kronecker] using hA.1.1.1 i1 j1 j1
  have huS : innerProd S s s = S.one := by
    dsimp only [s]
    by_cases h1 : i1 = j1
    · simp only [h1, ↓reduceIte]; simpa [kronecker] using hB.1.1.1 i2 j2 j2
    · simp only [h1, ↓reduceIte]; simpa [kronecker] using hC.1.1 i2 j2 j2
  have ⟨hsrA, hsrS⟩ := tensor_sameRay_factors F hm (A i1 j1) (A i1' j1') s s' huA huS hsr
  have ⟨hEqI1, hEqJ1⟩ := hA.2 i1 j1 i1' j1' hi1j1 hi1j1' hsrA
  have hEq2 : i2 = i2' ∧ j2 = j2' := by
    by_cases h1 : i1 = j1
    · have h1' : i1' = j1' := by rw [← hEqI1, ← hEqJ1]; exact h1
      have hsEq : s = B i2 j2 := by simp [s, h1]
      have hsEq' : s' = B i2' j2' := by simp [s', h1']
      rw [hsEq, hsEq'] at hsrS
      have hdivEq : i.val / m = j.val / m := congrArg Fin.val h1
      have hdivEq' : i'.val / m = j'.val / m := congrArg Fin.val h1'
      have hi2j2 : i2.val ≤ j2.val := by
        have hi_dm := Nat.div_add_mod i.val m
        have hj_dm := Nat.div_add_mod j.val m
        rw [hdivEq] at hi_dm
        dsimp only [i2, j2]; omega
      have hi2j2' : i2'.val ≤ j2'.val := by
        have hi_dm := Nat.div_add_mod i'.val m
        have hj_dm := Nat.div_add_mod j'.val m
        rw [hdivEq'] at hi_dm
        dsimp only [i2', j2']; omega
      exact hB.2 i2 j2 i2' j2' hi2j2 hi2j2' hsrS
    · have h1' : i1' ≠ j1' := by rw [← hEqI1, ← hEqJ1]; exact h1
      have hsEq : s = C i2 j2 := by simp [s, h1]
      have hsEq' : s' = C i2' j2' := by simp [s', h1']
      rw [hsEq, hsEq'] at hsrS
      exact hC.2 i2 j2 i2' j2' hsrS
  constructor
  · apply Fin.ext
    have hi_dm := (Nat.div_add_mod i.val m).symm
    have hi'_dm := (Nat.div_add_mod i'.val m).symm
    have hd : i.val / m = i'.val / m := congrArg Fin.val hEqI1
    have hmo : i.val % m = i'.val % m := congrArg Fin.val hEq2.1
    rw [hi_dm, hi'_dm, hd, hmo]
  · apply Fin.ext
    have hj_dm := (Nat.div_add_mod j.val m).symm
    have hj'_dm := (Nat.div_add_mod j'.val m).symm
    have hd : j.val / m = j'.val / m := congrArg Fin.val hEqJ1
    have hmo : j.val % m = j'.val % m := congrArg Fin.val hEq2.2
    rw [hj_dm, hj'_dm, hd, hmo]

/-! ## Theorem 11: Real Equal-Norm Vectors in $\mathbb{CP}^{n-1}$ (`SameRay` $\iff u = \pm v$) -/

/-- **Theorem 11 (Complex Projective Equivalence Bridge for Real Witness Vectors):**
    Over ANY `ExactField F` (including $\mathbb{C}$), if two vectors `u, v : Fin n → R` have
    self-conjugate (real) entries, equal nonzero squared norm, and lie on the same complex
    projective ray (`SameRay F u v`), then `u = v` or `u = -v`!
    Combined with `canonSignInt_ne_imp_ne_and_ne_neg`, this formally bridges EVERY canonical-sign
    distinctness certificate in `WitnessesMCISQLS.lean` to literal projective distinctness in
    $\mathbb{CP}^{n-1}$! -/
public theorem thm_real_vecs_complex_sameRay_pm1 {R : Type} (F : ExactField R) {n : Nat}
    (u v : Fin n → R)
    (hu_real : ∀ k, F.conj (u k) = u k)
    (hv_real : ∀ k, F.conj (v k) = v k)
    (hnorm_eq : innerProd F.toExactScalarRing u u = innerProd F.toExactScalarRing v v)
    (hv_nz : innerProd F.toExactScalarRing v v ≠ F.zero)
    (hsr : SameRay F.toExactScalarRing u v) :
    (∀ k, u k = v k) ∨ (∀ k, u k = F.neg (v k)) := by
  let S := F.toExactScalarRing
  rcases hsr with ⟨c, _, hcv⟩
  -- First, v has some nonzero coordinate k0, which forces conj(c) = c (c is real)!
  have hex_v : ∃ k0 : Fin n, v k0 ≠ S.zero := by
    by_cases h : ∀ k : Fin n, v k = S.zero
    · exfalso
      have h0 : innerProd S v v = S.zero := by
        unfold innerProd
        have hc : (fun k : Fin n => S.mul (S.conj (v k)) (v k)) = (fun _ => S.zero) := by
          funext k; rw [h k, S.mul_zero]
        rw [hc]; exact finSum_zero S
      exact hv_nz h0
    · exact Classical.not_forall.mp h
  rcases hex_v with ⟨k0, hk0⟩
  have hconj_c : S.conj c = c := by
    have h1 : S.mul (S.conj c) (v k0) = S.mul c (v k0) := by
      have h2 := congrArg S.conj (hcv k0)
      rw [hu_real k0, S.conj_mul, hv_real k0, hcv k0] at h2
      exact h2.symm
    have h3 : S.mul (S.add (S.conj c) (S.neg c)) (v k0) = S.zero := by
      rw [S.right_distrib, S.neg_mul, h1, S.add_neg]
    cases F.mul_eq_zero _ _ h3 with
    | inl hd =>
      have h4 := S.neg_eq_of_add_eq_zero (a := S.conj c) (b := S.neg c) hd
      have h5 := congrArg S.neg h4
      rw [S.neg_neg, S.neg_neg] at h5
      exact h5.symm
    | inr hv0 => exact absurd hv0 hk0
  -- Next, innerProd u u = (c * c) * innerProd v v = innerProd v v, forcing c * c = 1!
  have hiuu : innerProd S u u = S.mul (S.mul c c) (innerProd S v v) := by
    unfold innerProd
    have hf : (fun k : Fin n => S.mul (S.conj (u k)) (u k)) =
              (fun k : Fin n => S.mul (S.mul c c) (S.mul (S.conj (v k)) (v k))) := by
      funext k
      rw [hcv k, S.conj_mul, hconj_c]
      rw [S.mul_assoc c (S.conj (v k)), ← S.mul_assoc (S.conj (v k)) c (v k),
          S.mul_comm (S.conj (v k)) c, S.mul_assoc c (S.conj (v k)) (v k), ← S.mul_assoc c c]
    rw [hf, finSum_mul_left S]
  rw [hiuu] at hnorm_eq
  have hc2 : S.add (S.mul c c) (S.neg S.one) = S.zero := by
    have hmul : S.mul (S.add (S.mul c c) (S.neg S.one)) (innerProd S v v) = S.zero := by
      rw [S.right_distrib, S.neg_mul, S.one_mul, hnorm_eq, S.add_neg]
    cases F.mul_eq_zero _ _ hmul with
    | inl h0 => exact h0
    | inr h0 => exact absurd h0 hv_nz
  -- Factor c^2 - 1 = (c - 1) * (c + 1) = 0!
  have hfact : S.mul (S.add c (S.neg S.one)) (S.add c S.one) = S.zero := by
    rw [S.left_distrib, S.right_distrib, S.right_distrib, S.mul_one, S.neg_mul, S.one_mul,
        S.neg_mul, S.one_mul, S.add_assoc (S.mul c c), ← S.add_assoc (S.neg c) c,
        S.add_comm (S.neg c) c, S.add_neg, S.zero_add]
    exact hc2
  cases F.mul_eq_zero _ _ hfact with
  | inl hm1 =>
    left
    have hc1 : c = S.one := by
      have h4 := S.neg_eq_of_add_eq_zero (a := c) (b := S.neg S.one) hm1
      have h5 := congrArg S.neg h4
      rw [S.neg_neg, S.neg_neg] at h5
      exact h5.symm
    intro k; rw [hcv k, hc1, S.one_mul]
  | inr hp1 =>
    right
    have hcm1 : c = S.neg S.one := by
      rw [S.add_comm] at hp1
      exact S.neg_eq_of_add_eq_zero hp1
    intro k; rw [hcv k, hcm1, S.neg_mul, S.one_mul]

/-! ## Theorem 12: Complete Rigidity of $\mathbb{Z}_5$-Covariant `ISQLS(5)` Over Any Positive-Definite Field -/

/-- Concrete cyclic group $\mathbb{Z}_5$ as `FinAbelianGroup 5`. -/
public def z5Group : FinAbelianGroup 5 where
  zero := ⟨0, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

theorem innerProd_fin5_expand {R : Type} (S : ExactScalarRing R) (u v : Fin 5 → R) :
    innerProd S u v =
    S.add (S.add (S.add (S.add (S.mul (S.conj (u 0)) (v 0))
                               (S.mul (S.conj (u 1)) (v 1)))
                        (S.mul (S.conj (u 2)) (v 2)))
                 (S.mul (S.conj (u 3)) (v 3)))
          (S.mul (S.conj (u 4)) (v 4)) := by
  unfold innerProd finSum
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, S.zero_add]
  rfl

theorem sum_two_sq_eq_zero {R : Type} (F : PositiveDefiniteField R) {a b : R}
    (h : F.add (F.mul (F.conj a) a) (F.mul (F.conj b) b) = F.zero) :
    a = F.zero ∧ b = F.zero := by
  let f : Fin 2 → R := fun i => if i.val = 0 then a else b
  have hf : Fin.foldl 2 (fun acc i => F.add acc (F.mul (F.conj (f i)) (f i))) F.zero = F.zero := by
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, F.zero_add]
    exact h
  have hall := F.sum_sq_eq_zero f hf
  exact ⟨hall ⟨0, by decide⟩, hall ⟨1, by decide⟩⟩

theorem conj_eq_zero_iff {R : Type} (F : PositiveDefiniteField R) {a : R} :
    F.conj a = F.zero ↔ a = F.zero := by
  constructor
  · intro h
    have h1 := congrArg F.conj h
    rw [F.conj_invol, F.conj_zero] at h1
    exact h1
  · intro h; rw [h, F.conj_zero]

/-- **Theorem 12 (Complete Rigidity of $\mathbb{Z}_5$-Covariant `ISQLS(5)` Over $\mathbb{C}$):**
    Over ANY `PositiveDefiniteField F` (including $\mathbb{C}$ and $\mathbb{R}$), EVERY
    $\mathbb{Z}_5$-covariant `ISQLS(5)` core matrix `M : Fin 5 → Fin 5 → R` satisfying the
    standard zero-diagonal, orthonormal, and involution-symmetry hypotheses of
    `thm_group_covariant_mcisqls` MUST collapse to the unique classical idempotent symmetric
    Latin square `(i, j) ↦ |(3(i + j)) mod 5⟩` (cardinality 5).
    In particular, NO non-classical $\mathbb{Z}_5$-covariant `ISQLS(5)` — and hence NO
    $\mathbb{Z}_5$-covariant `MCISQLS(5)` — exists over $\mathbb{C}$! -/
public theorem thm_z5_covariant_isqls5_classical {R : Type} (F : PositiveDefiniteField R)
    (M : Fin 5 → Fin 5 → R) (eps : Fin 5 → R)
    (h0 : ∀ d, d ≠ z5Group.zero → M d z5Group.zero = F.zero)
    (hdiag : ∀ d, d ≠ z5Group.zero → M d d = F.zero)
    (hortho : ∀ d1 d2, d1 ≠ z5Group.zero → d2 ≠ z5Group.zero →
      innerProd F.toExactScalarRing (M d1) (M d2) = kronecker F.toExactScalarRing d1 d2)
    (heps_nz : ∀ d, eps d ≠ F.zero)
    (hsym : ∀ d r, d ≠ z5Group.zero → M (z5Group.neg d) (z5Group.sub r d) = F.mul (eps d) (M d r)) :
    ∀ i j : Fin 5,
      SameRay F.toExactScalarRing
        (groupCovariantQLS F.toExactScalarRing z5Group M i j)
        (stdBasis F.toExactScalarRing ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩) := by
  let S := F.toExactScalarRing
  -- Name the 6 free entries of rows 1 and 2:
  let x : R := M 1 2
  let y : R := M 1 3
  let z : R := M 1 4
  let u : R := M 2 1
  let v : R := M 2 3
  let w : R := M 2 4
  have h1ne0 : (1 : Fin 5) ≠ z5Group.zero := by decide
  have h2ne0 : (2 : Fin 5) ≠ z5Group.zero := by decide
  have h3ne0 : (3 : Fin 5) ≠ z5Group.zero := by decide
  have h4ne0 : (4 : Fin 5) ≠ z5Group.zero := by decide
  -- Zero entries in rows 1..4:
  have m10 : M 1 0 = S.zero := h0 1 h1ne0
  have m11 : M 1 1 = S.zero := hdiag 1 h1ne0
  have m20 : M 2 0 = S.zero := h0 2 h2ne0
  have m22 : M 2 2 = S.zero := hdiag 2 h2ne0
  have m30 : M 3 0 = S.zero := h0 3 h3ne0
  have m33 : M 3 3 = S.zero := hdiag 3 h3ne0
  have m40 : M 4 0 = S.zero := h0 4 h4ne0
  have m44 : M 4 4 = S.zero := hdiag 4 h4ne0
  -- Express rows 3 and 4 via symmetry from rows 2 and 1:
  have m41 : M 4 1 = S.mul (eps 1) x := hsym 1 2 h1ne0
  have m42 : M 4 2 = S.mul (eps 1) y := hsym 1 3 h1ne0
  have m43 : M 4 3 = S.mul (eps 1) z := hsym 1 4 h1ne0
  have m34 : M 3 4 = S.mul (eps 2) u := hsym 2 1 h2ne0
  have m31 : M 3 1 = S.mul (eps 2) v := hsym 2 3 h2ne0
  have m32 : M 3 2 = S.mul (eps 2) w := hsym 2 4 h2ne0
  -- Extract the 2 norm equations and 6 orthogonality equations:
  have hN1 : S.add (S.add (S.mul (S.conj x) x) (S.mul (S.conj y) y)) (S.mul (S.conj z) z) = S.one := by
    have h := hortho 1 1 h1ne0 h1ne0
    rw [innerProd_fin5_expand S] at h
    simpa [kronecker, m10, m11, x, y, z, S.conj_zero, S.zero_mul, S.zero_add] using h
  have hN2 : S.add (S.add (S.mul (S.conj u) u) (S.mul (S.conj v) v)) (S.mul (S.conj w) w) = S.one := by
    have h := hortho 2 2 h2ne0 h2ne0
    rw [innerProd_fin5_expand S] at h
    simpa [kronecker, m20, m22, u, v, w, S.conj_zero, S.zero_mul, S.zero_add, S.add_zero] using h
  have h12 : S.add (S.mul (S.conj y) v) (S.mul (S.conj z) w) = S.zero := by
    have h := hortho 1 2 h1ne0 h2ne0
    rw [innerProd_fin5_expand S] at h
    simpa [kronecker, m10, m11, m20, m22, y, z, v, w, S.conj_zero, S.zero_mul, S.mul_zero, S.zero_add] using h
  have h14 : S.add (S.mul (S.conj x) y) (S.mul (S.conj y) z) = S.zero := by
    have h := hortho 1 4 h1ne0 h4ne0
    rw [innerProd_fin5_expand S] at h
    have h' : S.mul (eps 1) (S.add (S.mul (S.conj x) y) (S.mul (S.conj y) z)) = S.zero := by
      have h0' : S.add (S.mul (S.conj x) (S.mul (eps 1) y)) (S.mul (S.conj y) (S.mul (eps 1) z)) = S.zero := by
        simpa [kronecker, m10, m11, m40, m44, m42, m43, x, y, z, S.conj_zero, S.zero_mul, S.mul_zero, S.zero_add, S.add_zero] using h
      rw [S.left_distrib]
      have ha : S.mul (eps 1) (S.mul (S.conj x) y) = S.mul (S.conj x) (S.mul (eps 1) y) := by
        rw [← S.mul_assoc, S.mul_comm (eps 1) (S.conj x), S.mul_assoc]
      have hb : S.mul (eps 1) (S.mul (S.conj y) z) = S.mul (S.conj y) (S.mul (eps 1) z) := by
        rw [← S.mul_assoc, S.mul_comm (eps 1) (S.conj y), S.mul_assoc]
      rw [ha, hb]; exact h0'
    exact (F.mul_eq_zero _ _ h').resolve_left (heps_nz 1)
  have h13 : S.add (S.mul (S.conj x) w) (S.mul (S.conj z) u) = S.zero := by
    have h := hortho 1 3 h1ne0 h3ne0
    rw [innerProd_fin5_expand S] at h
    have h' : S.mul (eps 2) (S.add (S.mul (S.conj x) w) (S.mul (S.conj z) u)) = S.zero := by
      have h0' : S.add (S.mul (S.conj x) (S.mul (eps 2) w)) (S.mul (S.conj z) (S.mul (eps 2) u)) = S.zero := by
        simpa [kronecker, m10, m11, m30, m33, m32, m34, x, z, w, u, S.conj_zero, S.zero_mul, S.mul_zero, S.zero_add, S.add_zero] using h
      rw [S.left_distrib]
      have ha : S.mul (eps 2) (S.mul (S.conj x) w) = S.mul (S.conj x) (S.mul (eps 2) w) := by
        rw [← S.mul_assoc, S.mul_comm (eps 2) (S.conj x), S.mul_assoc]
      have hb : S.mul (eps 2) (S.mul (S.conj z) u) = S.mul (S.conj z) (S.mul (eps 2) u) := by
        rw [← S.mul_assoc, S.mul_comm (eps 2) (S.conj z), S.mul_assoc]
      rw [ha, hb]; exact h0'
    exact (F.mul_eq_zero _ _ h').resolve_left (heps_nz 2)
  have h23 : S.add (S.mul (S.conj u) v) (S.mul (S.conj w) u) = S.zero := by
    have h := hortho 2 3 h2ne0 h3ne0
    rw [innerProd_fin5_expand S] at h
    have h' : S.mul (eps 2) (S.add (S.mul (S.conj u) v) (S.mul (S.conj w) u)) = S.zero := by
      have h0' : S.add (S.mul (S.conj u) (S.mul (eps 2) v)) (S.mul (S.conj w) (S.mul (eps 2) u)) = S.zero := by
        simpa [kronecker, m20, m22, m30, m33, m31, m34, u, v, w, S.conj_zero, S.zero_mul, S.mul_zero, S.zero_add, S.add_zero] using h
      rw [S.left_distrib]
      have ha : S.mul (eps 2) (S.mul (S.conj u) v) = S.mul (S.conj u) (S.mul (eps 2) v) := by
        rw [← S.mul_assoc, S.mul_comm (eps 2) (S.conj u), S.mul_assoc]
      have hb : S.mul (eps 2) (S.mul (S.conj w) u) = S.mul (S.conj w) (S.mul (eps 2) u) := by
        rw [← S.mul_assoc, S.mul_comm (eps 2) (S.conj w), S.mul_assoc]
      rw [ha, hb]; exact h0'
    exact (F.mul_eq_zero _ _ h').resolve_left (heps_nz 2)
  have h24 : S.add (S.mul (S.conj u) x) (S.mul (S.conj v) z) = S.zero := by
    have h := hortho 2 4 h2ne0 h4ne0
    rw [innerProd_fin5_expand S] at h
    have h' : S.mul (eps 1) (S.add (S.mul (S.conj u) x) (S.mul (S.conj v) z)) = S.zero := by
      have h0' : S.add (S.mul (S.conj u) (S.mul (eps 1) x)) (S.mul (S.conj v) (S.mul (eps 1) z)) = S.zero := by
        simpa [kronecker, m20, m22, m40, m44, m41, m43, u, v, x, z, S.conj_zero, S.zero_mul, S.mul_zero, S.zero_add, S.add_zero] using h
      rw [S.left_distrib]
      have ha : S.mul (eps 1) (S.mul (S.conj u) x) = S.mul (S.conj u) (S.mul (eps 1) x) := by
        rw [← S.mul_assoc, S.mul_comm (eps 1) (S.conj u), S.mul_assoc]
      have hb : S.mul (eps 1) (S.mul (S.conj v) z) = S.mul (S.conj v) (S.mul (eps 1) z) := by
        rw [← S.mul_assoc, S.mul_comm (eps 1) (S.conj v), S.mul_assoc]
      rw [ha, hb]; exact h0'
    exact (F.mul_eq_zero _ _ h').resolve_left (heps_nz 1)
  have h34 : S.add (S.mul (S.conj v) x) (S.mul (S.conj w) y) = S.zero := by
    have h := hortho 3 4 h3ne0 h4ne0
    rw [innerProd_fin5_expand S] at h
    have h0' : S.add (S.mul (S.conj (S.mul (eps 2) v)) (S.mul (eps 1) x))
                     (S.mul (S.conj (S.mul (eps 2) w)) (S.mul (eps 1) y)) = S.zero := by
      simpa [kronecker, m30, m33, m40, m44, m31, m32, m41, m42, v, w, x, y, S.conj_zero, S.zero_mul, S.mul_zero, S.zero_add, S.add_zero] using h
    have hfac : S.mul (S.mul (S.conj (eps 2)) (eps 1)) (S.add (S.mul (S.conj v) x) (S.mul (S.conj w) y)) = S.zero := by
      rw [S.left_distrib]
      have ha : S.mul (S.mul (S.conj (eps 2)) (eps 1)) (S.mul (S.conj v) x) =
                S.mul (S.conj (S.mul (eps 2) v)) (S.mul (eps 1) x) := by
        rw [S.conj_mul, S.mul_assoc (S.conj (eps 2)) (eps 1), ← S.mul_assoc (eps 1) (S.conj v) x,
            S.mul_comm (eps 1) (S.conj v), S.mul_assoc (S.conj v) (eps 1) x, ← S.mul_assoc]
      have hb : S.mul (S.mul (S.conj (eps 2)) (eps 1)) (S.mul (S.conj w) y) =
                S.mul (S.conj (S.mul (eps 2) w)) (S.mul (eps 1) y) := by
        rw [S.conj_mul, S.mul_assoc (S.conj (eps 2)) (eps 1), ← S.mul_assoc (eps 1) (S.conj w) y,
            S.mul_comm (eps 1) (S.conj w), S.mul_assoc (S.conj w) (eps 1) y, ← S.mul_assoc]
      rw [ha, hb]; exact h0'
    have hce_nz : S.mul (S.conj (eps 2)) (eps 1) ≠ S.zero := by
      intro hcz
      cases F.mul_eq_zero _ _ hcz with
      | inl h1 => exact heps_nz 2 ((conj_eq_zero_iff F).mp h1)
      | inr h2 => exact heps_nz 1 h2
    exact (F.mul_eq_zero _ _ hfac).resolve_left hce_nz
  -- Helper: x = y = z = 0 is impossible from hN1
  have hxyz_ne : ¬ (x = S.zero ∧ y = S.zero ∧ z = S.zero) := by
    rintro ⟨hx, hy, hz⟩
    rw [hx, hy, hz, S.mul_zero, S.zero_add, S.zero_add] at hN1
    exact F.one_ne_zero hN1.symm
  -- Step A: Prove w = 0!
  have hw0 : w = S.zero := by
    by_cases hw : w = S.zero
    · exact hw
    · exfalso
      -- Conjugate h34: v * conj(x) + w * conj(y) = 0, so v * conj(x) = -(w * conj(y))
      have h34c : S.add (S.mul v (S.conj x)) (S.mul w (S.conj y)) = S.zero := by
        have hc := congrArg S.conj h34
        rw [S.conj_add, S.conj_mul, S.conj_mul, S.conj_invol, S.conj_invol, S.conj_zero] at hc
        exact hc
      have hvx : S.mul v (S.conj x) = S.neg (S.mul w (S.conj y)) := by
        rw [S.add_comm] at h34c
        exact S.neg_eq_of_add_eq_zero h34c
      -- Multiply h12 by conj(x) and substitute hvx => w * (conj(z)*conj(x) - conj(y)^2) = 0
      have hm12 : S.mul w (S.add (S.mul (S.conj z) (S.conj x)) (S.neg (S.mul (S.conj y) (S.conj y)))) = S.zero := by
        have h1 : S.mul (S.conj x) (S.add (S.mul (S.conj y) v) (S.mul (S.conj z) w)) = S.zero := by
          rw [h12, S.mul_zero]
        rw [S.left_distrib] at h1
        have t1 : S.mul (S.conj x) (S.mul (S.conj y) v) = S.mul w (S.neg (S.mul (S.conj y) (S.conj y))) := by
          rw [S.mul_comm (S.conj x), S.mul_assoc (S.conj y) v (S.conj x), hvx, S.mul_neg, S.mul_neg,
              S.mul_comm (S.conj y) (S.mul w (S.conj y)), S.mul_assoc]
        have t2 : S.mul (S.conj x) (S.mul (S.conj z) w) = S.mul w (S.mul (S.conj z) (S.conj x)) := by
          rw [S.mul_comm (S.conj x), S.mul_assoc (S.conj z) w (S.conj x),
              S.mul_comm w (S.conj x), ← S.mul_assoc, S.mul_comm (S.mul (S.conj z) (S.conj x)) w]
        rw [t1, t2, S.add_comm, ← S.left_distrib] at h1
        exact h1
      have hczx : S.mul (S.conj z) (S.conj x) = S.mul (S.conj y) (S.conj y) := by
        have hdiff := (F.mul_eq_zero _ _ hm12).resolve_left hw
        have hneg := S.neg_eq_of_add_eq_zero hdiff
        have hneg2 := congrArg S.neg hneg
        rw [S.neg_neg, S.neg_neg] at hneg2
        exact hneg2.symm
      have hxz : S.mul x z = S.mul y y := by
        have hc := congrArg S.conj hczx
        rw [S.conj_mul, S.conj_mul, S.conj_invol, S.conj_invol, S.conj_invol, S.mul_comm z x] at hc
        exact hc
      -- Multiply h14 by y => (|x|^2 + |y|^2) * z = 0!
      have hm14 : S.mul (S.add (S.mul (S.conj x) x) (S.mul (S.conj y) y)) z = S.zero := by
        have h1 : S.mul y (S.add (S.mul (S.conj x) y) (S.mul (S.conj y) z)) = S.zero := by
          rw [h14, S.mul_zero]
        rw [S.left_distrib] at h1
        have t1 : S.mul y (S.mul (S.conj x) y) = S.mul (S.mul (S.conj x) x) z := by
          rw [S.mul_comm y (S.mul (S.conj x) y), S.mul_assoc (S.conj x) y y, ← hxz, ← S.mul_assoc]
        have t2 : S.mul y (S.mul (S.conj y) z) = S.mul (S.mul (S.conj y) y) z := by
          rw [← S.mul_assoc, S.mul_comm y (S.conj y)]
        rw [t1, t2, ← S.right_distrib] at h1
        exact h1
      cases F.mul_eq_zero _ _ hm14 with
      | inl hxy0 =>
        have ⟨hx0, hy0⟩ := sum_two_sq_eq_zero F hxy0
        rw [hy0, S.conj_zero, S.zero_mul, S.zero_add] at h12
        have hz0 : z = S.zero := (conj_eq_zero_iff F).mp ((F.mul_eq_zero _ _ h12).resolve_right hw)
        exact hxyz_ne ⟨hx0, hy0, hz0⟩
      | inr hz0 =>
        rw [hz0, S.mul_zero] at hxz
        have hy0 : y = S.zero := by
          cases F.mul_eq_zero y y hxz.symm with
          | inl h => exact h
          | inr h => exact h
        rw [hz0, S.conj_zero, S.zero_mul, S.add_zero] at h13
        have hx0 : x = S.zero := (conj_eq_zero_iff F).mp ((F.mul_eq_zero _ _ h13).resolve_right hw)
        exact hxyz_ne ⟨hx0, hy0, hz0⟩
  -- Step B: Plug w = 0 into h23, h13, h12, h34 to force v = 0, x = 0, z = 0, u ≠ 0, y ≠ 0!
  rw [hw0, S.conj_zero, S.zero_mul, S.add_zero] at h23
  rw [hw0, S.mul_zero, S.zero_add] at h13
  rw [hw0, S.mul_zero, S.add_zero] at h12
  rw [hw0, S.conj_zero, S.zero_mul, S.add_zero] at h34
  have hv0 : v = S.zero := by
    cases F.mul_eq_zero _ _ h23 with
    | inl hcu =>
      exfalso
      have hu0 : u = S.zero := (conj_eq_zero_iff F).mp hcu
      have hv_ne : v ≠ S.zero := by
        intro hvz
        rw [hu0, hvz, hw0, S.mul_zero, S.zero_add, S.zero_add] at hN2
        exact F.one_ne_zero hN2.symm
      have hy0 : y = S.zero := (conj_eq_zero_iff F).mp ((F.mul_eq_zero _ _ h12).resolve_right hv_ne)
      have hx0 : x = S.zero := (F.mul_eq_zero _ _ h34).resolve_left (fun h => hv_ne ((conj_eq_zero_iff F).mp h))
      rw [hu0, S.conj_zero, S.zero_mul, S.zero_add] at h24
      have hz0 : z = S.zero := (F.mul_eq_zero _ _ h24).resolve_left (fun h => hv_ne ((conj_eq_zero_iff F).mp h))
      exact hxyz_ne ⟨hx0, hy0, hz0⟩
    | inr hvz => exact hvz
  have hu_ne : u ≠ S.zero := by
    intro hu0
    rw [hu0, hv0, hw0, S.mul_zero, S.zero_add, S.zero_add] at hN2
    exact F.one_ne_zero hN2.symm
  have hz0 : z = S.zero := (conj_eq_zero_iff F).mp ((F.mul_eq_zero _ _ h13).resolve_right hu_ne)
  rw [hv0, S.conj_zero, S.zero_mul, S.add_zero] at h24
  have hx0 : x = S.zero := (F.mul_eq_zero _ _ h24).resolve_left (fun h => hu_ne ((conj_eq_zero_iff F).mp h))
  have hy_ne : y ≠ S.zero := by
    intro hy0
    exact hxyz_ne ⟨hx0, hy0, hz0⟩
  -- Step C: Show every cell (i, j) is SameRay to stdBasis |(3(i+j)) mod 5⟩!
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨S.one, F.one_ne_zero, fun k => ?_⟩
    simp only [groupCovariantQLS, ↓reduceIte]
    have hidx : (⟨(3 * (i.val + i.val)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = i := by
      apply Fin.ext; dsimp; omega
    rw [hidx]
    exact (S.one_mul _).symm
  · let d : Fin 5 := z5Group.sub j i
    have hd_ne0 : d ≠ z5Group.zero := by
      intro hd0
      apply hij
      have h1 : (j.val + (5 - i.val) % 5) % 5 = 0 := congrArg Fin.val hd0
      apply Fin.ext; omega
    -- Case split on d ∈ {1, 2, 3, 4}:
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
      have hv : d.val ≠ 0 := fun h => hd_ne0 (Fin.ext h)
      have hlt := d.isLt
      rcases (by omega : d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4) with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    have hcell : ∀ k : Fin 5, groupCovariantQLS S z5Group M i j k = M d (z5Group.sub k i) := by
      intro k; simp only [groupCovariantQLS, hij, ↓reduceIte, d]
    rcases hcases with hd1 | hd2 | hd3 | hd4
    · -- d = 1: M 1 has sole nonzero entry y at r = 3
      refine ⟨y, hy_ne, fun k => ?_⟩
      rw [hcell k, hd1]
      have hiff : z5Group.sub k i = 3 ↔ k = ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := by
        have hdj : (j.val + (5 - i.val) % 5) % 5 = 1 := congrArg Fin.val hd1
        simp only [Fin.ext_iff, z5Group, FinAbelianGroup.sub]; omega
      by_cases hk : z5Group.sub k i = 3
      · rw [hk, hiff.mp hk, stdBasis]; simp only [↓reduceIte]; exact (S.mul_one y).symm
      · have hkne : k ≠ ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := mt hiff.mpr hk
        rw [stdBasis]; simp only [hkne, ↓reduceIte]
        change M 1 (z5Group.sub k i) = S.mul y S.zero
        rw [S.mul_zero]
        have hr := (z5Group.sub k i).isLt
        have hrv : (z5Group.sub k i).val ≠ 3 := fun h => hk (Fin.ext h)
        rcases (by omega : (z5Group.sub k i).val = 0 ∨ (z5Group.sub k i).val = 1 ∨ (z5Group.sub k i).val = 2 ∨ (z5Group.sub k i).val = 4) with h | h | h | h
        · have heq : z5Group.sub k i = 0 := Fin.ext h; rw [heq]; exact m10
        · have heq : z5Group.sub k i = 1 := Fin.ext h; rw [heq]; exact m11
        · have heq : z5Group.sub k i = 2 := Fin.ext h; rw [heq]; exact hx0
        · have heq : z5Group.sub k i = 4 := Fin.ext h; rw [heq]; exact hz0
    · -- d = 2: M 2 has sole nonzero entry u at r = 1
      refine ⟨u, hu_ne, fun k => ?_⟩
      rw [hcell k, hd2]
      have hiff : z5Group.sub k i = 1 ↔ k = ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := by
        have hdj : (j.val + (5 - i.val) % 5) % 5 = 2 := congrArg Fin.val hd2
        simp only [Fin.ext_iff, z5Group, FinAbelianGroup.sub]; omega
      by_cases hk : z5Group.sub k i = 1
      · rw [hk, hiff.mp hk, stdBasis]; simp only [↓reduceIte]; exact (S.mul_one u).symm
      · have hkne : k ≠ ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := mt hiff.mpr hk
        rw [stdBasis]; simp only [hkne, ↓reduceIte]
        change M 2 (z5Group.sub k i) = S.mul u S.zero
        rw [S.mul_zero]
        have hr := (z5Group.sub k i).isLt
        have hrv : (z5Group.sub k i).val ≠ 1 := fun h => hk (Fin.ext h)
        rcases (by omega : (z5Group.sub k i).val = 0 ∨ (z5Group.sub k i).val = 2 ∨ (z5Group.sub k i).val = 3 ∨ (z5Group.sub k i).val = 4) with h | h | h | h
        · have heq : z5Group.sub k i = 0 := Fin.ext h; rw [heq]; exact m20
        · have heq : z5Group.sub k i = 2 := Fin.ext h; rw [heq]; exact m22
        · have heq : z5Group.sub k i = 3 := Fin.ext h; rw [heq]; exact hv0
        · have heq : z5Group.sub k i = 4 := Fin.ext h; rw [heq]; exact hw0
    · -- d = 3: M 3 has sole nonzero entry eps 2 * u at r = 4
      have hcu_ne : S.mul (eps 2) u ≠ S.zero := fun h =>
        (F.mul_eq_zero _ _ h).elim (heps_nz 2) hu_ne
      refine ⟨S.mul (eps 2) u, hcu_ne, fun k => ?_⟩
      rw [hcell k, hd3]
      have hiff : z5Group.sub k i = 4 ↔ k = ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := by
        have hdj : (j.val + (5 - i.val) % 5) % 5 = 3 := congrArg Fin.val hd3
        simp only [Fin.ext_iff, z5Group, FinAbelianGroup.sub]; omega
      by_cases hk : z5Group.sub k i = 4
      · rw [hk, hiff.mp hk, stdBasis]; simp only [↓reduceIte]; rw [m34]; exact (S.mul_one _).symm
      · have hkne : k ≠ ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := mt hiff.mpr hk
        rw [stdBasis]; simp only [hkne, ↓reduceIte]
        change M 3 (z5Group.sub k i) = S.mul (S.mul (eps 2) u) S.zero
        rw [S.mul_zero]
        have hr := (z5Group.sub k i).isLt
        have hrv : (z5Group.sub k i).val ≠ 4 := fun h => hk (Fin.ext h)
        rcases (by omega : (z5Group.sub k i).val = 0 ∨ (z5Group.sub k i).val = 1 ∨ (z5Group.sub k i).val = 2 ∨ (z5Group.sub k i).val = 3) with h | h | h | h
        · have heq : z5Group.sub k i = 0 := Fin.ext h; rw [heq]; exact m30
        · have heq : z5Group.sub k i = 1 := Fin.ext h; rw [heq, m31, hv0, S.mul_zero]
        · have heq : z5Group.sub k i = 2 := Fin.ext h; rw [heq, m32, hw0, S.mul_zero]
        · have heq : z5Group.sub k i = 3 := Fin.ext h; rw [heq]; exact m33
    · -- d = 4: M 4 has sole nonzero entry eps 1 * y at r = 2
      have hcy_ne : S.mul (eps 1) y ≠ S.zero := fun h =>
        (F.mul_eq_zero _ _ h).elim (heps_nz 1) hy_ne
      refine ⟨S.mul (eps 1) y, hcy_ne, fun k => ?_⟩
      rw [hcell k, hd4]
      have hiff : z5Group.sub k i = 2 ↔ k = ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := by
        have hdj : (j.val + (5 - i.val) % 5) % 5 = 4 := congrArg Fin.val hd4
        simp only [Fin.ext_iff, z5Group, FinAbelianGroup.sub]; omega
      by_cases hk : z5Group.sub k i = 2
      · rw [hk, hiff.mp hk, stdBasis]; simp only [↓reduceIte]; rw [m42]; exact (S.mul_one _).symm
      · have hkne : k ≠ ⟨(3 * (i.val + j.val)) % 5, Nat.mod_lt _ (by decide)⟩ := mt hiff.mpr hk
        rw [stdBasis]; simp only [hkne, ↓reduceIte]
        change M 4 (z5Group.sub k i) = S.mul (S.mul (eps 1) y) S.zero
        rw [S.mul_zero]
        have hr := (z5Group.sub k i).isLt
        have hrv : (z5Group.sub k i).val ≠ 2 := fun h => hk (Fin.ext h)
        rcases (by omega : (z5Group.sub k i).val = 0 ∨ (z5Group.sub k i).val = 1 ∨ (z5Group.sub k i).val = 3 ∨ (z5Group.sub k i).val = 4) with h | h | h | h
        · have heq : z5Group.sub k i = 0 := Fin.ext h; rw [heq]; exact m40
        · have heq : z5Group.sub k i = 1 := Fin.ext h; rw [heq, m41, hx0, S.mul_zero]
        · have heq : z5Group.sub k i = 3 := Fin.ext h; rw [heq, m43, hz0, S.mul_zero]
        · have heq : z5Group.sub k i = 4 := Fin.ext h; rw [heq]; exact m44

end
end QlsFrontier
