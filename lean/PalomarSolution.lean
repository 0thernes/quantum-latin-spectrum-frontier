module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar Comparator Solution (`PalomarSolution.lean`)

Complete zero-`sorry`, zero-`native_decide` implementation discharging all 31 Palomar
Comparator targets directly from `Solution.lean`.
-/

namespace Palomar

open Challenge

public theorem thm_isqls4_impossible : Stmt_isqls4_impossible := Solution.prove_isqls4_impossible
public theorem thm_z5_covariant_isqls5_classical : Stmt_z5_covariant_isqls5_classical := Solution.prove_z5_covariant_isqls5_classical
public theorem thm_bjorck_non_cyclotomic : Stmt_bjorck_non_cyclotomic := Solution.prove_bjorck_non_cyclotomic
public theorem thm_bjorck_alpha_pow_ne_one : Stmt_bjorck_alpha_pow_ne_one := Solution.prove_bjorck_alpha_pow_ne_one
public theorem thm_hadamard_schur_isQLS : Stmt_hadamard_schur_isQLS := Solution.prove_hadamard_schur_isQLS
public theorem thm_dual_punctured_odd_order : Stmt_dual_punctured_odd_order := Solution.prove_dual_punctured_odd_order
public theorem thm_dual_punctured_subspaces_disjoint : Stmt_dual_punctured_subspaces_disjoint := Solution.prove_dual_punctured_subspaces_disjoint
public theorem thm_group_covariant_mcisqls : Stmt_group_covariant_mcisqls := Solution.prove_group_covariant_mcisqls
public theorem thm_mcisqls_direct_product : Stmt_mcisqls_direct_product := Solution.prove_mcisqls_direct_product
public theorem thm_mcisqls_direct_product_maximal : Stmt_mcisqls_direct_product_maximal := Solution.prove_mcisqls_direct_product_maximal
public theorem thm_real_vecs_complex_sameRay_pm1 : Stmt_real_vecs_complex_sameRay_pm1 := Solution.prove_real_vecs_complex_sameRay_pm1
public theorem thm_mcisqls7_rational_family : Stmt_mcisqls7_rational_family := Solution.prove_mcisqls7_rational_family
public theorem thm_mcisqls11_rational_family : Stmt_mcisqls11_rational_family := Solution.prove_mcisqls11_rational_family
public theorem thm_bjorck_p23_card_528 : Stmt_bjorck_p23_card_528 := Solution.prove_bjorck_p23_card_528
public theorem thm_bjorck_p11_p19_p31_cyclic_venn : Stmt_bjorck_p11_p19_p31_cyclic_venn := Solution.prove_bjorck_p11_p19_p31_cyclic_venn
public theorem thm_bjorck_p7_card_41 : Stmt_bjorck_p7_card_41 := Solution.prove_bjorck_p7_card_41
public theorem thm_petrescu_p7_card_45 : Stmt_petrescu_p7_card_45 := Solution.prove_petrescu_p7_card_45
public theorem thm_golden_poa5_card_20 : Stmt_golden_poa5_card_20 := Solution.prove_golden_poa5_card_20
public theorem thm_sparse_qls5_card_25 : Stmt_sparse_qls5_card_25 := Solution.prove_sparse_qls5_card_25
public theorem thm_mcisqls_7_half_int : Stmt_mcisqls_7_half_int := Solution.prove_mcisqls_7_half_int
public theorem thm_mcisqls_7_quarter_int : Stmt_mcisqls_7_quarter_int := Solution.prove_mcisqls_7_quarter_int
public theorem thm_mcisqls_8_zsqrt2 : Stmt_mcisqls_8_zsqrt2 := Solution.prove_mcisqls_8_zsqrt2
public theorem thm_mcisqls_9_f32_golden : Stmt_mcisqls_9_f32_golden := Solution.prove_mcisqls_9_f32_golden
public theorem thm_mcisqls_11_third_int : Stmt_mcisqls_11_third_int := Solution.prove_mcisqls_11_third_int
public theorem thm_mcisqls_11_fifth_int : Stmt_mcisqls_11_fifth_int := Solution.prove_mcisqls_11_fifth_int
public theorem thm_mcisqls_13_cubic : Stmt_mcisqls_13_cubic := Solution.prove_mcisqls_13_cubic
public theorem thm_mcisqls_16_biquad : Stmt_mcisqls_16_biquad := Solution.prove_mcisqls_16_biquad
public theorem thm_mcisqls_17_int : Stmt_mcisqls_17_int := Solution.prove_mcisqls_17_int
public theorem thm_mcisqls_19_int : Stmt_mcisqls_19_int := Solution.prove_mcisqls_19_int
public theorem thm_mcisqls_23_zsqrt2 : Stmt_mcisqls_23_zsqrt2 := Solution.prove_mcisqls_23_zsqrt2
public theorem thm_adversarial_boundary_checks : Stmt_adversarial_boundary_checks := Solution.prove_adversarial_boundary_checks

end Palomar
