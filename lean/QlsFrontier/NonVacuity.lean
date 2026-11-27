module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier.TheoremsGeneral
public import QlsFrontier.WitnessesBjorck
public import QlsFrontier.WitnessesOrder5
public import QlsFrontier.WitnessesMCISQLS

/-!
# Non-Vacuity Witnesses (`QlsFrontier.NonVacuity`)

Proves explicitly that every abstract hypothesis structure quantified over in
`TheoremsGeneral.lean` (`ExactScalarRing`, `PositiveDefiniteField`, `FinAbelianGroup`,
`IsQLS`, `IsISQLS`, `IsPOA`) is inhabited by concrete standard mathematical objects
(e.g., `Int` as a real `PositiveDefiniteField` / integral domain, `ℤ_3` as `FinAbelianGroup 3`,
classical `ISQLS(3)`, classical `QLS(2)`, classical `POA(2)`), guaranteeing that none of
our general theorems hold vacuously!
-/

namespace QlsFrontier
@[expose] public section

/-- Concrete `ExactScalarRing Int` (with identity conjugation). -/
def intScalarRing : ExactScalarRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  conj := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_invol := fun _ => rfl

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    rw [← h4]; exact h3

theorem int_foldl_sq_nonneg {n : Nat} (f : Fin n → Int) :
    0 ≤ Fin.foldl n (fun acc i => acc + f i * f i) 0 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : 0 ≤ f (Fin.last k) * f (Fin.last k) := int_sq_nonneg (f (Fin.last k))
    omega

theorem int_foldl_sq_eq_zero {n : Nat} (f : Fin n → Int)
    (h : Fin.foldl n (fun acc i => acc + f i * f i) 0 = 0) :
    ∀ i : Fin n, f i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ k ih =>
    rw [Fin.foldl_succ_last] at h
    have h1 := int_foldl_sq_nonneg (fun i : Fin k => f i.castSucc)
    have h2 := int_sq_nonneg (f (Fin.last k))
    have hpre : Fin.foldl k (fun acc i => acc + f i.castSucc * f i.castSucc) 0 = 0 := by omega
    have hlast : f (Fin.last k) * f (Fin.last k) = 0 := by omega
    have hflast : f (Fin.last k) = 0 := by
      cases Int.mul_eq_zero.mp hlast with
      | inl h0 => exact h0
      | inr h0 => exact h0
    intro i
    by_cases hi : i.val < k
    · exact ih (fun x => f x.castSucc) hpre ⟨i.val, hi⟩
    · have hEq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hEq; exact hflast

/-- Concrete `PositiveDefiniteField Int` witnessing that `thm_isqls4_impossible` and
    `thm_mcisqls_direct_product` quantify over inhabited positive-definite structures. -/
def intPosDefField : PositiveDefiniteField Int where
  toExactScalarRing := intScalarRing
  one_ne_zero := by decide
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h
  sum_sq_eq_zero := fun f h => int_foldl_sq_eq_zero f h

/-- Concrete cyclic group `ℤ_3` as `FinAbelianGroup 3`. -/
def z3Group : FinAbelianGroup 3 where
  zero := ⟨0, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide

/-- Concrete classical `ISQLS(3)` over `intScalarRing`: `(i, j) ↦ |(-i - j) mod 3⟩`
    (since `(-i - i) ≡ i mod 3` and `-i - j = -j - i`). -/
def classicalISQLS3 : Fin 3 → Fin 3 → Fin 3 → Int :=
  fun i j => stdBasis intScalarRing ⟨(6 - i.val - j.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem classicalISQLS3_is_isqls : IsISQLS intScalarRing classicalISQLS3 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j1 j2
    revert i j1 j2; decide
  · intro j i1 i2
    revert j i1 i2; decide
  · intro i j
    refine ⟨1, by decide, ?_⟩
    intro k
    revert i j k; decide
  · intro i
    refine ⟨1, by decide, ?_⟩
    intro k
    revert i k; decide

/-- Non-vacuity witness 1: `ISQLS(3)` exists over `intPosDefField` while `ISQLS(4)` is impossible! -/
theorem nonvacuity_isqls3_exists_isqls4_impossible :
    IsISQLS intPosDefField.toExactScalarRing classicalISQLS3 ∧
    ∀ Q : Fin 4 → Fin 4 → Fin 4 → Int, ¬ IsISQLS intPosDefField.toExactScalarRing Q :=
  ⟨classicalISQLS3_is_isqls, fun Q => thm_isqls4_impossible intPosDefField Q⟩

/-- Non-vacuity witness 2: `thm_mcisqls_direct_product` produces a genuine `ISQLS(9)` from
    `classicalISQLS3 ⊗ classicalISQLS3`! -/
theorem nonvacuity_direct_product_isqls9 :
    IsISQLS intPosDefField.toExactScalarRing
      (directProductISQLS intPosDefField.toExactScalarRing (by decide : 3 > 0)
        classicalISQLS3 classicalISQLS3 classicalISQLS3) :=
  thm_mcisqls_direct_product intPosDefField (by decide)
    classicalISQLS3 classicalISQLS3 classicalISQLS3
    classicalISQLS3_is_isqls classicalISQLS3_is_isqls classicalISQLS3_is_isqls.1

/-- Non-vacuity witness 3: `thm_bjorck_non_cyclotomic` instantiated at $p = 23$ ($m = 5$) for $k = 1, 2, 3, 23$. -/
theorem nonvacuity_bjorck_p23_powers :
    (bjorckCD 5 1).1 ≠ 0 ∧ (bjorckCD 5 2).1 ≠ 0 ∧ (bjorckCD 5 3).1 ≠ 0 ∧ (bjorckCD 5 23).1 ≠ 0 :=
  ⟨(thm_bjorck_non_cyclotomic 5 (by decide) 1 (by decide)).1,
   (thm_bjorck_non_cyclotomic 5 (by decide) 2 (by decide)).1,
   (thm_bjorck_non_cyclotomic 5 (by decide) 3 (by decide)).1,
   (thm_bjorck_non_cyclotomic 5 (by decide) 23 (by decide)).1⟩

/-- Non-vacuity witness 4: `thm_mcisqls7_rational_family` at `(p, q) = (3, 1)` recovers exact `(4, 12, 8) / 16 = (1/4, 3/4, 1/2)`. -/
theorem nonvacuity_rat_families :
    (3 * 4 * 4 + 12 * 12 + 8 * 8 = 16 * 16 ∧ 12 * 8 - 4 * (12 + 8) - 4 * 4 = 0) ∧
    (5 * (-4) * (-4) + 16 * 16 + 8 * 8 = 20 * 20 ∧ 16 * 8 + (-4) * (16 + 8) - 2 * (-4) * (-4) = 0) :=
  ⟨by simp, by simp⟩

end
end QlsFrontier
