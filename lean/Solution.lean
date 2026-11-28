module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

/-!
# Complete Zero-`sorry` Solution (`Solution.lean`)

Discharges all 31 headline theorem statements in `Challenge.lean`.
-/

namespace Solution

open QlsFrontier Challenge

public theorem prove_isqls4_impossible : Stmt_isqls4_impossible :=
  fun {_} F Q => thm_isqls4_impossible F Q

public theorem prove_z5_covariant_isqls5_classical : Stmt_z5_covariant_isqls5_classical :=
  fun {_} F M eps h0 hd ho hn hs => thm_z5_covariant_isqls5_classical F M eps h0 hd ho hn hs

public theorem prove_bjorck_non_cyclotomic : Stmt_bjorck_non_cyclotomic :=
  fun m hm k hk => thm_bjorck_non_cyclotomic m hm k hk

public theorem prove_bjorck_alpha_pow_ne_one : Stmt_bjorck_alpha_pow_ne_one :=
  ⟨fun {_} S m hm α hq hi k hk => thm_bjorck_alpha_pow_ne_one S m hm α hq hi k hk,
   fun {_} S m α ht => thm_bjorck_paley_hadamard_cancel S m α ht,
   bjorck_paley_autocorr_exact⟩

public theorem prove_hadamard_schur_isQLS : Stmt_hadamard_schur_isQLS :=
  fun {_} S {_} inv H1 H2 perm permInv hl hr h1 h2 =>
    thm_hadamard_schur_isQLS S inv H1 H2 perm permInv hl hr h1 h2

public theorem prove_dual_punctured_odd_order : Stmt_dual_punctured_odd_order :=
  fun {_} S m hm A P Q1 Q2 hA hP hQ1 hQ2 h1 h2 =>
    thm_dual_punctured_odd_order S m hm A P Q1 Q2 hA hP hQ1 hQ2 h1 h2

public theorem prove_dual_punctured_subspaces_disjoint : Stmt_dual_punctured_subspaces_disjoint :=
  fun {_} F {_} {_} u v hu htop hbot =>
    thm_dual_punctured_subspaces_disjoint F u v hu htop hbot

public theorem prove_group_covariant_mcisqls : Stmt_group_covariant_mcisqls :=
  fun {_} S h1ne0 {_} G M eps h0 hd ho hu hn hs =>
    thm_group_covariant_mcisqls S h1ne0 G M eps h0 hd ho hu hn hs

public theorem prove_mcisqls_direct_product : Stmt_mcisqls_direct_product :=
  fun {_} F {_} {_} hm A B C hA hB hC =>
    thm_mcisqls_direct_product F hm A B C hA hB hC

public theorem prove_mcisqls_direct_product_maximal : Stmt_mcisqls_direct_product_maximal :=
  fun {_} F {_} {_} hm A B C hA hB hC =>
    thm_mcisqls_direct_product_maximal F hm A B C hA hB hC

public theorem prove_real_vecs_complex_sameRay_pm1 : Stmt_real_vecs_complex_sameRay_pm1 :=
  fun {_} F {_} u v hur hvr hne hnz hsr =>
    thm_real_vecs_complex_sameRay_pm1 F u v hur hvr hne hnz hsr

public theorem prove_mcisqls7_rational_family : Stmt_mcisqls7_rational_family :=
  fun p q => thm_mcisqls7_rational_family p q

public theorem prove_mcisqls11_rational_family : Stmt_mcisqls11_rational_family :=
  fun p q => thm_mcisqls11_rational_family p q

public theorem prove_bjorck_p23_card_528 : Stmt_bjorck_p23_card_528 :=
  ⟨bjorck_p23_528_valid_perm, bjorck_p23_528_reps_len,
   bjorck_p23_528_reps_in_bounds, bjorck_p23_528_pairwise_distinct⟩

public theorem prove_bjorck_p11_p19_p31_cyclic_venn : Stmt_bjorck_p11_p19_p31_cyclic_venn :=
  ⟨⟨bjorck_p11_120_valid_perm, bjorck_p11_120_reps_len,
    bjorck_p11_120_reps_in_bounds, bjorck_p11_120_pairwise_distinct⟩,
   ⟨bjorck_p19_360_valid_perm, bjorck_p19_360_reps_len,
    bjorck_p19_360_reps_in_bounds, bjorck_p19_360_pairwise_distinct⟩,
   ⟨bjorck_p31_960_valid_perm, bjorck_p31_960_reps_len,
    bjorck_p31_960_reps_in_bounds, bjorck_p31_960_pairwise_distinct⟩⟩

public theorem prove_bjorck_p7_card_41 : Stmt_bjorck_p7_card_41 :=
  ⟨bjorck_p7_41_valid_perm, bjorck_p7_41_reps_len,
   bjorck_p7_41_reps_in_bounds, bjorck_p7_41_pairwise_distinct⟩

public theorem prove_petrescu_p7_card_45 : Stmt_petrescu_p7_card_45 :=
  ⟨petrescu_bh76_is_hadamard, petrescu_p7_valid_perm,
   petrescu_p7_reps_len, petrescu_p7_reps_in_bounds, petrescu_p7_pairwise_distinct⟩

public theorem prove_golden_poa5_card_20 : Stmt_golden_poa5_card_20 :=
  ⟨golden_poa5_exact_ortho, golden_poa5_card_20⟩

public theorem prove_sparse_qls5_card_25 : Stmt_sparse_qls5_card_25 :=
  ⟨sparse_qls5_25_exact_ortho, sparse_qls5_25_card_25⟩

public theorem prove_mcisqls_7_half_int : Stmt_mcisqls_7_half_int :=
  ⟨mcisqls7_half_valid, mcisqls7_half_upper, mcisqls7_half_distinct28⟩

public theorem prove_mcisqls_7_quarter_int : Stmt_mcisqls_7_quarter_int :=
  ⟨mcisqls7_quarter_valid, mcisqls7_quarter_upper, mcisqls7_quarter_distinct28⟩

public theorem prove_mcisqls_8_zsqrt2 : Stmt_mcisqls_8_zsqrt2 :=
  ⟨mcisqls8_zsqrt2_valid, mcisqls8_zsqrt2_upper, mcisqls8_zsqrt2_distinct36⟩

public theorem prove_mcisqls_9_f32_golden : Stmt_mcisqls_9_f32_golden :=
  ⟨mcisqls9_golden_valid, mcisqls9_golden_upper, mcisqls9_golden_distinct45⟩

public theorem prove_mcisqls_11_third_int : Stmt_mcisqls_11_third_int :=
  ⟨mcisqls11_third_valid, mcisqls11_third_upper, mcisqls11_third_distinct66⟩

public theorem prove_mcisqls_11_fifth_int : Stmt_mcisqls_11_fifth_int :=
  ⟨mcisqls11_fifth_valid, mcisqls11_fifth_upper, mcisqls11_fifth_distinct66⟩

public theorem prove_mcisqls_13_cubic : Stmt_mcisqls_13_cubic :=
  ⟨mcisqls13_cubic_valid, mcisqls13_cubic_upper, mcisqls13_cubic_distinct91⟩

public theorem prove_mcisqls_16_biquad : Stmt_mcisqls_16_biquad :=
  ⟨mcisqls16_biquad_valid, mcisqls16_biquad_upper, mcisqls16_biquad_distinct136⟩

public theorem prove_mcisqls_17_int : Stmt_mcisqls_17_int :=
  ⟨mcisqls17_valid, mcisqls17_upper, mcisqls17_distinct153⟩

public theorem prove_mcisqls_19_int : Stmt_mcisqls_19_int :=
  ⟨mcisqls19_valid, mcisqls19_upper, mcisqls19_distinct190⟩

public theorem prove_mcisqls_23_zsqrt2 : Stmt_mcisqls_23_zsqrt2 :=
  ⟨mcisqls23_zsqrt2_valid, mcisqls23_zsqrt2_upper, mcisqls23_zsqrt2_distinct276⟩

public theorem prove_adversarial_boundary_checks : Stmt_adversarial_boundary_checks :=
  all_adversarial_boundary_checks

end Solution
