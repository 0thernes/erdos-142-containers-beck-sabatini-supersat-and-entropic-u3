/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Axiom Verification Audit (`VerifyAxioms.lean`):
Audits `#print axioms` across every headline theorem of Pillars 1-5, all 10 paired
positive/negative controls, and all 15 Palomar `Solution` discharges.
Every target must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/
import FrontierSplit
import Solution

-- Pillar 1: Hypergraph Containers & Yang Deferred Constraints
#print axioms FrontierSplit.HypergraphContainers.kw_graph_container_theorem
#print axioms FrontierSplit.HypergraphContainers.subsets_nodup_card_le_pow2
#print axioms FrontierSplit.HypergraphContainers.container_family_counting_bound
#print axioms FrontierSplit.HypergraphContainers.bms3_hypergraph_container_theorem
#print axioms FrontierSplit.HypergraphContainers.yang_deferred_constraint_container_counting
#print axioms FrontierSplit.HypergraphContainers.yang_deferred_z7_ap3_c7_strict_gain

-- Pillar 2: Biased (1:q) Maker-Breaker & Beck Potential Criteria
#print axioms FrontierSplit.biased_game_exclusive
#print axioms FrontierSplit.beck_biased_breaker_potential_win
#print axioms FrontierSplit.beck_uniform_biased_breaker_win
#print axioms FrontierSplit.erdos_selfridge_1973_uniform
#print axioms FrontierSplit.beck_uniform_biased_maker_win
#print axioms FrontierSplit.kap_pairDeg_le
#print axioms FrontierSplit.kap_biased_breaker_win_all_nk
#print axioms FrontierSplit.kap_biased_maker_win_all_nk
#print axioms FrontierSplit.kap_biased_3ap_exact_transition_n5

-- Pillar 3: Sabatini Class-2 Nilpotent & Non-Abelian Coset Transfer
#print axioms FrontierSplit.nonabelian_subgroup_coset_transfer
#print axioms FrontierSplit.class2_commutator_order_bound
#print axioms FrontierSplit.sabatini_class2_abelian_transfer
#print axioms FrontierSplit.heisGroup_isClass2
#print axioms FrontierSplit.heisGroup_nonabelian
#print axioms FrontierSplit.sabatini_heisenberg_all_moduli_transfer
#print axioms FrontierSplit.sabatini_dihedral_all_m_transfer
#print axioms FrontierSplit.nonabelian_eq_vs_prog_left_coset_S3

-- Pillar 4: Supersaturation Shockwave & Asymmetric 4-AP Decoupling
#print axioms FrontierSplit.kap_linear_supersat_exact
#print axioms FrontierSplit.supersat_edge_shockwave_N3_to_10
#print axioms FrontierSplit.varnavides_all_k_quadratic_supersaturation
#print axioms FrontierSplit.popular_difference_all_k_lower
#print axioms FrontierSplit.asymmetric_4ap_u3_decoupling
#print axioms FrontierSplit.offdiag_4ap_overtake_z5
#print axioms FrontierSplit.offdiag_4ap_const_eighth_all_even
#print axioms FrontierSplit.offdiag_4ap_const_196th_all_N

-- Pillar 5: Zero-Log Entropic U^3/U^4 & Hiep Han Discrete Knapp Paraboloid
#print axioms FrontierSplit.nat_am_gm
#print axioms FrontierSplit.nat_weighted_am_gm
#print axioms FrontierSplit.exact_gibbs_kl_nonneg
#print axioms FrontierSplit.exact_mutual_info_nonneg
#print axioms FrontierSplit.exact_cmi_nonneg
#print axioms FrontierSplit.exact_loomis_whitney_3d
#print axioms FrontierSplit.entropic_u3_4ap_kl_nonneg
#print axioms FrontierSplit.entropic_u4_5ap_kl_nonneg
#print axioms FrontierSplit.linear_spectral_positivity_fails_4ap_z11
#print axioms FrontierSplit.knapp_paraboloid_card_all_primes
#print axioms FrontierSplit.knapp_paraboloid_energy_all_primes
#print axioms FrontierSplit.knapp_paraboloid_ap3_all_primes
#print axioms FrontierSplit.knapp_isotropic4_concrete_p3_p5

-- 10 Paired Positive Non-Vacuity Witnesses & Negative/Adversarial Controls
#print axioms FrontierSplit.control_p1_pos_bms3_nonvacuous_z5_ap3
#print axioms FrontierSplit.control_p1_neg_indep_and_irref_necessity
#print axioms FrontierSplit.control_p2_pos_beck_breaker_and_maker_nonvacuous
#print axioms FrontierSplit.control_p2_neg_erdos_selfridge_sharp_at_2_pow_k_minus_1
#print axioms FrontierSplit.control_p3_pos_heis2_and_s3_transfer_nonvacuous
#print axioms FrontierSplit.control_p3_neg_S3_not_class2
#print axioms FrontierSplit.control_p4_pos_u3_decoupling_and_supersat_nonvacuous
#print axioms FrontierSplit.control_p4_neg_coprimality_needed_z6
#print axioms FrontierSplit.control_p5_pos_knapp_both_mod4_regimes_and_lw_sharp
#print axioms FrontierSplit.control_p5_neg_knapp_p2_failure_and_gibbs_sum_necessity

-- All 15 Palomar Solution Discharges
#print axioms Solution.solve_kleitman_winston_graph_container_and_counting
#print axioms Solution.solve_balogh_morris_samotij_3uniform_scythe
#print axioms Solution.solve_yang_deferred_constraint_counting_and_z7_gain
#print axioms Solution.solve_beck_biased_breaker_and_erdos_selfridge
#print axioms Solution.solve_beck_biased_maker_pair_degree_criterion
#print axioms Solution.solve_kap_biased_thresholds_all_nk_and_n5_transition
#print axioms Solution.solve_sabatini_class2_abelian_transfer
#print axioms Solution.solve_sabatini_heisenberg_and_dihedral_all_moduli
#print axioms Solution.solve_nonabelian_eq_vs_prog_left_coset_s3
#print axioms Solution.solve_supersaturation_shockwave_and_linear_bound
#print axioms Solution.solve_varnavides_all_k_quadratic_and_popular_difference
#print axioms Solution.solve_asymmetric_4ap_u3_decoupling_and_offdiag_avoidance
#print axioms Solution.solve_exact_zero_log_gibbs_cmi_and_loomis_whitney_3d
#print axioms Solution.solve_entropic_u3_u4_positivity_vs_linear_spectral_failure
#print axioms Solution.solve_knapp_paraboloid_exact_energy_and_ap3_all_odd_primes
