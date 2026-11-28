module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import PalomarSolution
import QlsFrontier.NonVacuity
import QlsFrontier.AdversarialTests

/-!
# Strict Kernel Axiom Audit (`VerifyAxioms.lean`)

Prints exact transitive axiom footprints for all 31 Palomar headline targets,
all 9 non-vacuity witnesses, and all 8 adversarial boundary refutations (48 declarations).
Every single declaration MUST depend strictly on a subset of
`{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `_native`, zero custom axioms!
-/

#print axioms Palomar.thm_isqls4_impossible
#print axioms Palomar.thm_z5_covariant_isqls5_classical
#print axioms Palomar.thm_bjorck_non_cyclotomic
#print axioms Palomar.thm_bjorck_alpha_pow_ne_one
#print axioms Palomar.thm_hadamard_schur_isQLS
#print axioms Palomar.thm_dual_punctured_odd_order
#print axioms Palomar.thm_dual_punctured_subspaces_disjoint
#print axioms Palomar.thm_group_covariant_mcisqls
#print axioms Palomar.thm_mcisqls_direct_product
#print axioms Palomar.thm_mcisqls_direct_product_maximal
#print axioms Palomar.thm_real_vecs_complex_sameRay_pm1
#print axioms Palomar.thm_mcisqls7_rational_family
#print axioms Palomar.thm_mcisqls11_rational_family
#print axioms Palomar.thm_bjorck_p23_card_528
#print axioms Palomar.thm_bjorck_p11_p19_p31_cyclic_venn
#print axioms Palomar.thm_bjorck_p7_card_41
#print axioms Palomar.thm_petrescu_p7_card_45
#print axioms Palomar.thm_golden_poa5_card_20
#print axioms Palomar.thm_sparse_qls5_card_25
#print axioms Palomar.thm_mcisqls_7_half_int
#print axioms Palomar.thm_mcisqls_7_quarter_int
#print axioms Palomar.thm_mcisqls_8_zsqrt2
#print axioms Palomar.thm_mcisqls_9_f32_golden
#print axioms Palomar.thm_mcisqls_11_third_int
#print axioms Palomar.thm_mcisqls_11_fifth_int
#print axioms Palomar.thm_mcisqls_13_cubic
#print axioms Palomar.thm_mcisqls_16_biquad
#print axioms Palomar.thm_mcisqls_17_int
#print axioms Palomar.thm_mcisqls_19_int
#print axioms Palomar.thm_mcisqls_23_zsqrt2
#print axioms Palomar.thm_adversarial_boundary_checks

#print axioms QlsFrontier.nonvacuity_isqls3_exists_isqls4_impossible
#print axioms QlsFrontier.nonvacuity_direct_product_isqls9
#print axioms QlsFrontier.nonvacuity_bjorck_p23_powers
#print axioms QlsFrontier.nonvacuity_rat_families
#print axioms QlsFrontier.nonvacuity_dual_punctured_qls3
#print axioms QlsFrontier.nonvacuity_group_covariant_z3
#print axioms QlsFrontier.nonvacuity_direct_product_maximal_rat
#print axioms QlsFrontier.nonvacuity_hadamard_schur_qls1
#print axioms QlsFrontier.nonvacuity_z5_classical_isqls5

#print axioms QlsFrontier.refute_bjorck_m0_cyclotomic
#print axioms QlsFrontier.refute_tampered_mcisqls7_fails
#print axioms QlsFrontier.refute_tampered_mcisqls8_wrong_eps
#print axioms QlsFrontier.refute_tampered_poa5_fails
#print axioms QlsFrontier.refute_tampered_petrescu_fails
#print axioms QlsFrontier.refute_bjorck_p23_id_perm_collapses
#print axioms QlsFrontier.refute_tampered_mcisqls16_fails
#print axioms QlsFrontier.refute_tampered_mcisqls13_fails
