module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import QlsFrontier

/-!
# Statement-Only Headline Challenge Definitions (`Challenge.lean`)

Exports all 31 headline theorem statement abbreviations (`Stmt_*`) verified by the
6-kernel Palomar Comparator (`comparator.json`). Kept well under Palomar's strict
1,000-line / 100 KiB limit.
-/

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
